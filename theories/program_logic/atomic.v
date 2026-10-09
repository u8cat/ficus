(* This file is originally part of Iris (bi/lib/atomic.v,
   program_logic/atomic.v), and it has been modified for Ficus.

   Copyright: Iris developers and contributors
   Copyright (C) 2025-2026 Zichen Zhang, Simon Oddershede Gregersen,
   and Joseph Tassarotti
   SPDX-License-Identifier: BSD-3-Clause OR LGPL-3.0-or-later *)

From stdpp Require Import coPset namespaces.
From iris.bi Require Export bi updates.
From iris.bi.lib Require Import fixpoint_mono.
From iris.proofmode Require Import coq_tactics proofmode reduction.
From ficus.program_logic Require Export weakest_precondition.
From ficus.program_logic Require Import basic_reasoning_rules.

(** Conveniently split a conjunction on both assumption and conclusion. *)
Local Tactic Notation "iSplitWith" constr(H) :=
  iApply (bi.and_parallel with H); iSplit; iIntros H.

Section definition.
  Context `{!wupdGS Σ}.
  Context {TA TB : tele}.
  Implicit Types
    (Wo Wi : iWorld Σ) (* outer/inner worlds *)
    (α : TA → iProp Σ) (* atomic pre-condition *)
    (P : iProp Σ) (* abortion condition *)
    (β : TA → TB → iProp Σ) (* atomic post-condition *)
    (Φ : TA → TB → iProp Σ) (* post-condition *)
  .

  (** atomic_acc as the "introduction form" of atomic updates: An accessor
      that can be aborted back to [P]. *)
  Definition atomic_acc Wo Wi α P β Φ : iProp Σ :=
    |=⟨Wo,Wi⟩=> ∃.. x, α x ∗
          ((α x =⟨Wi,Wo⟩=∗ P) ∧ (∀.. y, β x y =⟨Wi,Wo⟩=∗ Φ x y)).
  Global Instance atomic_acc_ne n :
    Proper (
        dist n ==> dist n ==>
        pointwise_relation TA (dist n) ==>
        dist n ==>
        pointwise_relation TA (pointwise_relation TB (dist n)) ==>
        pointwise_relation TA (pointwise_relation TB (dist n)) ==>
        dist n
    ) atomic_acc.
  Proof. solve_proper. Qed.
  Global Instance atomic_acc_proper :
    Proper (
        (≡) ==> (≡) ==>
        pointwise_relation TA (≡) ==>
        (≡) ==>
        pointwise_relation TA (pointwise_relation TB (≡)) ==>
        pointwise_relation TA (pointwise_relation TB (≡)) ==>
        (≡)
    ) atomic_acc.
  Proof. solve_proper. Qed.

  Lemma atomic_acc_wand Wo Wi α P1 P2 β Φ1 Φ2 :
    ((P1 -∗ P2) ∧ (∀.. x y, Φ1 x y -∗ Φ2 x y)) -∗
    (atomic_acc Wo Wi α P1 β Φ1 -∗ atomic_acc Wo Wi α P2 β Φ2).
  Proof.
    iIntros "HP12 AS". iMod "AS" as (x) "[Hα Hclose]".
    iModIntro. iExists x. iFrame "Hα". iSplit.
    - iIntros "Hα". iDestruct "Hclose" as "[Hclose _]".
      iApply "HP12". iApply "Hclose". done.
    - iIntros (y) "Hβ". iDestruct "Hclose" as "[_ Hclose]".
      iApply "HP12". iApply "Hclose". done.
  Qed.

  Lemma atomic_acc_mask Wo Wi α P β Φ :
    atomic_acc Wo Wi α P β Φ ⊣⊢ ∀ W, atomic_acc (W<+>Wo) (W<+>Wi) α P β Φ.
  Proof.
    iSplit; last first.
    { iIntros "Hstep". iSpecialize ("Hstep" $! ⊥). by setoid_rewrite (left_id ⊥ (<+>)%iworld). }
    iIntros ">Hstep" (W).
    iDestruct "Hstep" as (x) "[Hα Hclose]".
    iIntros "!>".
    iExists x. iFrame. iSplitWith "Hclose".
    - iIntros "Hα". iMod ("Hclose" with "Hα") as "$". done.
    - iIntros (y) "Hβ". iMod ("Hclose" with "Hβ") as "$". done.
  Qed.

  Lemma atomic_acc_mask_weaken Wo1 Wo2 Wi α P β Φ :
    Wo1 ⊑ Wo2 →
    atomic_acc Wo1 Wi α P β Φ -∗ atomic_acc Wo2 Wi α P β Φ.
  Proof.
    iIntros (HW) "Hstep".
    iMod (wupd_world_subseteq Wo1) as "Hclose1"; first done.
    iMod "Hstep" as (x) "[Hα Hclose2]". iIntros "!>". iExists x.
    iFrame. iSplitWith "Hclose2".
    - iIntros "Hα". iMod ("Hclose2" with "Hα") as "$". done.
    - iIntros (y) "Hβ". iMod ("Hclose2" with "Hβ") as "$". done.
  Qed.

  (** atomic_update as a fixed-point of the equation
   AU = atomic_acc α AU β Q
  *)
  Context Wo Wi α β Φ.

  Definition atomic_update_pre (Ψ : () → iProp Σ) (_ : ()) : iProp Σ :=
    atomic_acc Wo Wi α (Ψ ()) β Φ.

  Local Instance atomic_update_pre_mono : BiMonoPred atomic_update_pre.
  Proof.
    constructor.
    - iIntros (P1 P2 ??) "#HP12". iIntros ([]) "AU".
      iApply (atomic_acc_wand with "[HP12] AU").
      iSplit; last by eauto. iApply "HP12".
    - intros ??. solve_proper.
  Qed.

  Local Definition atomic_update_def :=
    bi_greatest_fixpoint atomic_update_pre ().

End definition.

(** Seal it *)
Local Definition atomic_update_aux : seal (@atomic_update_def).
Proof. by eexists. Qed.
Definition atomic_update := atomic_update_aux.(unseal).
Global Arguments atomic_update {Σ _ TA TB}.
Local Definition atomic_update_unseal :
  @atomic_update = _ := atomic_update_aux.(seal_eq).

Global Arguments atomic_acc {Σ _ TA TB} Wo Wi _ _ _ _ : simpl never.
Global Arguments atomic_update {Σ _ TA TB} Wo Wi _ _ _ : simpl never.

(** Notation: Atomic updates *)
(** We avoid '<<'/'>>' since those can also reasonably be infix operators
(and in fact Autosubst uses the latter). *)
Notation "'AU' '<{' ∃∃ x1 .. xn , α '}>' @ Wo , Wi '<{' ∀∀ y1 .. yn , β , 'COMM' Φ '}>'" :=
(* The way to read the [tele_app foo] here is that they convert the n-ary
function [foo] into a unary function taking a telescope as the argument. *)
  (atomic_update (TA:=TeleS (λ x1, .. (TeleS (λ xn, TeleO)) .. ))
                 (TB:=TeleS (λ y1, .. (TeleS (λ yn, TeleO)) .. ))
                 Wo Wi
                 (tele_app $ λ x1, .. (λ xn, α%I) ..)
                 (tele_app $ λ x1, .. (λ xn,
                         tele_app (λ y1, .. (λ yn, β%I) .. )
                        ) .. )
                 (tele_app $ λ x1, .. (λ xn,
                         tele_app (λ y1, .. (λ yn, Φ%I) .. )
                        ) .. )
  )
  (at level 20, Wo, Wi, α, β, Φ at level 200, x1 binder, xn binder, y1 binder, yn binder,
   format "'[hv   ' 'AU'  '<{'  '[' ∃∃  x1  ..  xn ,  '/' α  ']' '}>'  '/' @  '[' Wo ,  '/' Wi ']'  '/' '<{'  '[' ∀∀  y1  ..  yn ,  '/' β ,  '/' COMM  Φ  ']' '}>' ']'") : bi_scope.

Notation "'AU' '<{' ∃∃ x1 .. xn , α '}>' @ Wo , Wi '<{' β , 'COMM' Φ '}>'" :=
  (atomic_update (TA:=TeleS (λ x1, .. (TeleS (λ xn, TeleO)) .. ))
                 (TB:=TeleO)
                 Wo Wi
                 (tele_app $ λ x1, .. (λ xn, α%I) ..)
                 (tele_app $ λ x1, .. (λ xn, tele_app β%I) .. )
                 (tele_app $ λ x1, .. (λ xn, tele_app Φ%I) .. )
  )
  (at level 20, Wo, Wi, α, β, Φ at level 200, x1 binder, xn binder,
   format "'[hv   ' 'AU'  '<{'  '[' ∃∃  x1  ..  xn ,  '/' α  ']' '}>'  '/' @  '[' Wo ,  '/' Wi ']'  '/' '<{'  '[' β ,  '/' COMM  Φ  ']' '}>' ']'") : bi_scope.

Notation "'AU' '<{' α '}>' @ Wo , Wi '<{' ∀∀ y1 .. yn , β , 'COMM' Φ '}>'" :=
  (atomic_update (TA:=TeleO)
                 (TB:=TeleS (λ y1, .. (TeleS (λ yn, TeleO)) .. ))
                 Wo Wi
                 (tele_app α%I)
                 (tele_app $ tele_app (λ y1, .. (λ yn, β%I) ..))
                 (tele_app $ tele_app (λ y1, .. (λ yn, Φ%I) ..))
  )
  (at level 20, Wo, Wi, α, β, Φ at level 200, y1 binder, yn binder,
   format "'[hv   ' 'AU'  '<{'  '[' α  ']' '}>'  '/' @  '[' Wo ,  '/' Wi ']'  '/' '<{'  '[' ∀∀  y1  ..  yn ,  '/' β ,  '/' COMM  Φ  ']' '}>' ']'") : bi_scope.

Notation "'AU' '<{' α '}>' @ Wo , Wi '<{' β , 'COMM' Φ '}>'" :=
  (atomic_update (TA:=TeleO) (TB:=TeleO)
                 Wo Wi
                 (tele_app α%I)
                 (tele_app $ tele_app β%I)
                 (tele_app $ tele_app Φ%I)
  )
  (at level 20, Wo, Wi, α, β, Φ at level 200,
   format "'[hv   ' 'AU'  '<{'  '[' α  ']' '}>'  '/' @  '[' Wo ,  '/' Wi ']'  '/' '<{'  '[' β ,  '/' COMM  Φ  ']' '}>' ']'") : bi_scope.

(** Notation: Atomic accessors *)
Notation "'AACC' '<{' ∃∃ x1 .. xn , α , 'ABORT' P '}>' @ Wo , Wi '<{' ∀∀ y1 .. yn , β , 'COMM' Φ '}>'" :=
  (atomic_acc (TA:=TeleS (λ x1, .. (TeleS (λ xn, TeleO)) .. ))
              (TB:=TeleS (λ y1, .. (TeleS (λ yn, TeleO)) .. ))
              Wo Wi
              (tele_app $ λ x1, .. (λ xn, α%I) ..)
              P%I
              (tele_app $ λ x1, .. (λ xn,
                      tele_app (λ y1, .. (λ yn, β%I) .. )
                     ) .. )
              (tele_app $ λ x1, .. (λ xn,
                      tele_app (λ y1, .. (λ yn, Φ%I) .. )
                     ) .. )
  )
  (at level 20, Wo, Wi, α, P, β, Φ at level 200, x1 binder, xn binder, y1 binder, yn binder,
   format "'[hv     ' 'AACC'  '<{'  '[' ∃∃  x1  ..  xn ,  '/' α ,  '/' ABORT  P  ']' '}>'  '/' @  '[' Wo ,  '/' Wi ']'  '/' '<{'  '[' ∀∀  y1  ..  yn ,  '/' β ,  '/' COMM  Φ  ']' '}>' ']'") : bi_scope.

Notation "'AACC' '<{' ∃∃ x1 .. xn , α , 'ABORT' P '}>' @ Wo , Wi '<{' β , 'COMM' Φ '}>'" :=
  (atomic_acc (TA:=TeleS (λ x1, .. (TeleS (λ xn, TeleO)) .. ))
              (TB:=TeleO)
              Wo Wi
              (tele_app $ λ x1, .. (λ xn, α%I) ..)
              P%I
              (tele_app $ λ x1, .. (λ xn, tele_app β%I) .. )
              (tele_app $ λ x1, .. (λ xn, tele_app Φ%I) .. )
  )
  (at level 20, Wo, Wi, α, P, β, Φ at level 200, x1 binder, xn binder,
   format "'[hv     ' 'AACC'  '<{'  '[' ∃∃  x1  ..  xn ,  '/' α ,  '/' ABORT  P  ']' '}>'  '/' @  '[' Wo ,  '/' Wi ']'  '/' '<{'  '[' β ,  '/' COMM  Φ  ']' '}>' ']'") : bi_scope.

Notation "'AACC' '<{' α , 'ABORT' P '}>' @ Wo , Wi '<{' ∀∀ y1 .. yn , β , 'COMM' Φ '}>'" :=
  (atomic_acc (TA:=TeleO)
              (TB:=TeleS (λ y1, .. (TeleS (λ yn, TeleO)) .. ))
              Wo Wi
              (tele_app α%I)
              P%I
              (tele_app $ tele_app (λ y1, .. (λ yn, β%I) ..))
              (tele_app $ tele_app (λ y1, .. (λ yn, Φ%I) ..))
  )
  (at level 20, Wo, Wi, α, P, β, Φ at level 200, y1 binder, yn binder,
   format "'[hv     ' 'AACC'  '<{'  '[' α ,  '/' ABORT  P  ']' '}>'  '/' @  '[' Wo ,  '/' Wi ']'  '/' '<{'  '[' ∀∀  y1  ..  yn ,  '/' β ,  '/' COMM  Φ  ']' '}>' ']'") : bi_scope.

Notation "'AACC' '<{' α , 'ABORT' P '}>' @ Wo , Wi '<{' β , 'COMM' Φ '}>'" :=
  (atomic_acc (TA:=TeleO)
              (TB:=TeleO)
              Wo Wi
              (tele_app α%I)
              P%I
              (tele_app $ tele_app β%I)
              (tele_app $ tele_app Φ%I)
  )
  (at level 20, Wo, Wi, α, P, β, Φ at level 200,
   format "'[hv     ' 'AACC'  '<{'  '[' α ,  '/' ABORT  P  ']' '}>'  '/' @  '[' Wo ,  '/' Wi ']'  '/' '<{'  '[' β ,  '/' COMM  Φ  ']' '}>' ']'") : bi_scope.

(** Lemmas about AU *)
Section lemmas.
  Context `{!wupdGS Σ} {TA TB : tele}.
  Implicit Types (α : TA → iProp Σ) (β Φ : TA → TB → iProp Σ) (P : iProp Σ).

  Local Existing Instance atomic_update_pre_mono.

  (* Can't be in the section above as that fixes the parameters *)

  Global Instance atomic_update_ne n :
    Proper (
        (dist n) ==> (dist n) ==>
        pointwise_relation TA (dist n) ==>
        pointwise_relation TA (pointwise_relation TB (dist n)) ==>
        pointwise_relation TA (pointwise_relation TB (dist n)) ==>
        dist n
    ) atomic_update.
  Proof.
    rewrite atomic_update_unseal /atomic_update_def /atomic_update_pre.
    intros ??? ??? ??? ??? ???.
    f_equiv. solve_proper.
  Qed.

  Lemma atomic_update_mask_weaken Wo1 Wo2 Wi α β Φ :
    Wo1 ⊑ Wo2 →
    atomic_update Wo1 Wi α β Φ -∗ atomic_update Wo2 Wi α β Φ.
  Proof.
    rewrite atomic_update_unseal {2}/atomic_update_def /=.
    iIntros (Heo) "HAU".
    iApply (greatest_fixpoint_coiter _ (λ _, atomic_update_def Wo1 Wi α β Φ)); last done.
    iIntros "!> *". rewrite {1}/atomic_update_def /= greatest_fixpoint_unfold.
    iApply atomic_acc_mask_weaken. done.
  Qed.

  Local Lemma aupd_unfold Wo Wi α β Φ :
    atomic_update Wo Wi α β Φ ⊣⊢
    atomic_acc Wo Wi α (atomic_update Wo Wi α β Φ) β Φ.
  Proof.
    rewrite atomic_update_unseal /atomic_update_def /=. apply: greatest_fixpoint_unfold.
  Qed.

  (** The elimination form: an atomic accessor *)
  Lemma aupd_aacc Wo Wi α β Φ :
    atomic_update Wo Wi α β Φ ⊢
    atomic_acc Wo Wi α (atomic_update Wo Wi α β Φ) β Φ.
  Proof using Type*. by rewrite {1}aupd_unfold. Qed.

  (* This lets you eliminate atomic updates with iMod. *)
  Global Instance elim_mod_aupd φ Wo Wi W α β Φ Q Q' :
    (∀ R, ElimModal φ false false (|=⟨W,Wi⟩=> R) R Q Q') →
    ElimModal (φ ∧ Wo ⊑ W) false false
              (atomic_update Wo Wi α β Φ)
              (∃.. x, α x ∗
                       (α x =⟨Wi,W⟩=∗ atomic_update Wo Wi α β Φ) ∧
                       (∀.. y, β x y =⟨Wi,W⟩=∗ Φ x y))
              Q Q'.
  Proof.
    intros ?. rewrite /ElimModal /= =>-[??]. iIntros "[AU Hcont]".
    iPoseProof (aupd_aacc with "AU") as "AC".
    iMod (atomic_acc_mask_weaken with "AC"); first done.
    iApply "Hcont". done.
  Qed.

  (** The introduction lemma for atomic_update. This should usually not be used
  directly; use the [iAuIntro] tactic instead. *)
  Local Lemma aupd_intro P Q α β Wo Wi Φ :
    Absorbing P → Persistent P →
    (P ∧ Q ⊢ atomic_acc Wo Wi α Q β Φ) →
    P ∧ Q ⊢ atomic_update Wo Wi α β Φ.
  Proof.
    rewrite atomic_update_unseal {1}/atomic_update_def /=.
    iIntros (?? HAU) "[#HP HQ]".
    iApply (greatest_fixpoint_coiter _ (λ _, Q)); last done. iIntros "!>" ([]) "HQ".
    iApply HAU. iSplit; by iFrame.
  Qed.

  Lemma aacc_intro Wo Wi α P β Φ :
    Wi ⊑ Wo → ⊢ (∀.. x, α x -∗
    ((α x =⟨Wo⟩=∗ P) ∧ (∀.. y, β x y =⟨Wo⟩=∗ Φ x y)) -∗
    atomic_acc Wo Wi α P β Φ).
  Proof.
    iIntros (? x) "Hα Hclose".
    iApply wupd_world_intro; first world_solver. iIntros "Hclose'".
    iExists x. iFrame. iSplitWith "Hclose".
    - iIntros "Hα". iMod "Hclose'" as "_". iApply "Hclose". done.
    - iIntros (y) "Hβ". iMod "Hclose'" as "_". iApply "Hclose". done.
  Qed.

  (* This lets you open invariants etc. when the goal is an atomic accessor. *)
  Global Instance elim_acc_aacc {X} W1 W2 Wi (α' β' : X → iProp Σ) γ' α β Pas Φ :
    ElimAcc (X:=X) True (wupd W1 W2) (wupd W2 W1) α' β' γ'
            (atomic_acc W1 Wi α Pas β Φ)
            (λ x', atomic_acc W2 Wi α (β' x' ∗ (γ' x' -∗? Pas))%I β
                (λ.. x y, β' x' ∗ (γ' x' -∗? Φ x y))
            )%I.
  Proof.
    iIntros (_) "Hinner >Hacc". iDestruct "Hacc" as (x') "[Hα' Hclose]".
    iMod ("Hinner" with "Hα'") as (x) "[Hα Hclose']".
    iApply wupd_world_intro; first world_solver. iIntros "Hclose''".
    iExists x. iFrame. iSplitWith "Hclose'".
    - iIntros "Hα". iMod "Hclose''" as "_".
      iMod ("Hclose'" with "Hα") as "[Hβ' HPas]".
      iMod ("Hclose" with "Hβ'") as "Hγ'".
      iModIntro. destruct (γ' x'); iApply "HPas"; done.
    - iIntros (y) "Hβ". iMod "Hclose''" as "_".
      iMod ("Hclose'" with "Hβ") as "Hβ'".
      rewrite !tele_app_bind. iDestruct "Hβ'" as "[Hβ' HΦ]".
      iMod ("Hclose" with "Hβ'") as "Hγ'".
      iModIntro. destruct (γ' x'); iApply "HΦ"; done.
  Qed.

  (* Everything that fancy updates can eliminate without changing, atomic
  accessors can eliminate as well.  This is a forwarding instance needed because
  atomic_acc is becoming opaque. *)
  Global Instance elim_modal_acc p q φ P P' Wo Wi α Pas β Φ :
    (∀ Q, ElimModal φ p q P P' (|=⟨Wo,Wi⟩=> Q) (|=⟨Wo,Wi⟩=> Q)) →
    ElimModal φ p q P P'
              (atomic_acc Wo Wi α Pas β Φ)
              (atomic_acc Wo Wi α Pas β Φ).
  Proof. intros Helim. apply Helim. Qed.

  (** Lemmas for directly proving one atomic accessor in terms of another (or an
      atomic update).  These are only really useful when the atomic accessor you
      are trying to prove exactly corresponds to an atomic update/accessor you
      have as an assumption -- which is not very common. *)
  Lemma aacc_aacc {TA' TB' : tele} W1 W1' W2 W3
        α P β Φ
        (α' : TA' → iProp Σ) P' (β' Φ' : TA' → TB' → iProp Σ) :
    W1' ⊑ W1 →
    atomic_acc W1' W2 α P β Φ -∗
    (∀.. x, α x -∗ atomic_acc W2 W3 α' (α x ∗ (P =⟨W1⟩=∗ P')) β'
            (λ.. x' y', (α x ∗ (P =⟨W1⟩=∗ Φ' x' y'))
                    ∨ ∃.. y, β x y ∗ (Φ x y =⟨W1⟩=∗ Φ' x' y'))) -∗
    atomic_acc W1 W3 α' P' β' Φ'.
  Proof.
    iIntros (?) "Hupd Hstep".
    iMod (atomic_acc_mask_weaken with "Hupd") as (x) "[Hα Hclose]"; first done.
    iMod ("Hstep" with "Hα") as (x') "[Hα' Hclose']".
    iModIntro. iExists x'. iFrame "Hα'". iSplit.
    - iIntros "Hα'". iDestruct "Hclose'" as "[Hclose' _]".
      iMod ("Hclose'" with "Hα'") as "[Hα Hupd]".
      iDestruct "Hclose" as "[Hclose _]".
      iMod ("Hclose" with "Hα"). iApply "Hupd". auto.
    - iIntros (y') "Hβ'". iDestruct "Hclose'" as "[_ Hclose']".
      iMod ("Hclose'" with "Hβ'") as "Hres".
      rewrite !tele_app_bind. iDestruct "Hres" as "[[Hα HΦ']|Hcont]".
      + (* Abort the step we are eliminating *)
        iDestruct "Hclose" as "[Hclose _]".
        iMod ("Hclose" with "Hα") as "HP".
        iApply "HΦ'". done.
      + (* Complete the step we are eliminating *)
        iDestruct "Hclose" as "[_ Hclose]".
        iDestruct "Hcont" as (y) "[Hβ HΦ']".
        iMod ("Hclose" with "Hβ") as "HΦ".
        iApply "HΦ'". done.
  Qed.

  Lemma aacc_aupd {TA' TB' : tele} W1 W1' W2 W3
        α β Φ
        (α' : TA' → iProp Σ) P' (β' Φ' : TA' → TB' → iProp Σ) :
    W1' ⊑ W1 →
    atomic_update W1' W2 α β Φ -∗
    (∀.. x, α x -∗ atomic_acc W2 W3 α' (α x ∗ (atomic_update W1' W2 α β Φ =⟨W1⟩=∗ P')) β'
            (λ.. x' y', (α x ∗ (atomic_update W1' W2 α β Φ =⟨W1⟩=∗ Φ' x' y'))
                    ∨ ∃.. y, β x y ∗ (Φ x y =⟨W1⟩=∗ Φ' x' y'))) -∗
    atomic_acc W1 W3 α' P' β' Φ'.
  Proof.
    iIntros (?) "Hupd Hstep". iApply (aacc_aacc with "[Hupd] Hstep"); first done.
    iApply aupd_aacc; done.
  Qed.

  Lemma aacc_aupd_commit {TA' TB' : tele} W1 W1' W2 W3
        α β Φ
        (α' : TA' → iProp Σ) P' (β' Φ' : TA' → TB' → iProp Σ) :
    W1' ⊑ W1 →
    atomic_update W1' W2 α β Φ -∗
    (∀.. x, α x -∗ atomic_acc W2 W3 α' (α x ∗ (atomic_update W1' W2 α β Φ =⟨W1⟩=∗ P')) β'
            (λ.. x' y', ∃.. y, β x y ∗ (Φ x y =⟨W1⟩=∗ Φ' x' y'))) -∗
    atomic_acc W1 W3 α' P' β' Φ'.
  Proof.
    iIntros (?) "Hupd Hstep". iApply (aacc_aupd with "Hupd"); first done.
    iIntros (x) "Hα". iApply atomic_acc_wand; last first.
    { iApply "Hstep". done. }
    iSplit; first by eauto. iIntros (??) "?". rewrite !tele_app_bind. by iRight.
  Qed.

  Lemma aacc_aupd_abort {TA' TB' : tele} W1 W1' W2 W3
        α β Φ
        (α' : TA' → iProp Σ) P' (β' Φ' : TA' → TB' → iProp Σ) :
    W1' ⊑ W1 →
    atomic_update W1' W2 α β Φ -∗
    (∀.. x, α x -∗ atomic_acc W2 W3 α' (α x ∗ (atomic_update W1' W2 α β Φ =⟨W1⟩=∗ P')) β'
            (λ.. x' y', α x ∗ (atomic_update W1' W2 α β Φ =⟨W1⟩=∗ Φ' x' y'))) -∗
    atomic_acc W1 W3 α' P' β' Φ'.
  Proof.
    iIntros (?) "Hupd Hstep". iApply (aacc_aupd with "Hupd"); first done.
    iIntros (x) "Hα". iApply atomic_acc_wand; last first.
    { iApply "Hstep". done. }
    iSplit; first by eauto. iIntros (??) "?". rewrite !tele_app_bind. by iLeft.
  Qed.

End lemmas.

(** ProofMode support for atomic updates. *)
Section proof_mode.
  Context `{!wupdGS Σ} {TA TB : tele}.
  Implicit Types (α : TA → iProp Σ) (β Φ : TA → TB → iProp Σ) (P : iProp Σ).

  Lemma tac_aupd_intro Γp Γs n α β Wo Wi Φ P :
    P = env_to_prop Γs →
    envs_entails (Envs Γp Γs n) (atomic_acc Wo Wi α P β Φ) →
    envs_entails (Envs Γp Γs n) (atomic_update Wo Wi α β Φ).
  Proof.
    intros ->. rewrite envs_entails_unseal of_envs_eq /atomic_acc /=.
    setoid_rewrite env_to_prop_sound =>HAU.
    rewrite assoc. apply: aupd_intro. by rewrite -assoc.
  Qed.
End proof_mode.

(** * Now the coq-level tactics *)

Tactic Notation "iAuIntro" :=
  match goal with
  | |- envs_entails (Envs ?Γp ?Γs _) (atomic_update _ _ _ _ ?Φ) =>
      notypeclasses refine (tac_aupd_intro Γp Γs _ _ _ _ _ Φ _ _ _); [
        (* P = ...: make the P pretty *) pm_reflexivity
      | (* the new proof mode goal *) ]
  end.

(** Tactic to apply [aacc_intro]. This only really works well when you have
[α ?] already and pass it as [iAaccIntro with "Hα"]. Doing
[rewrite /atomic_acc /=] is an entirely legitimate alternative. *)
Tactic Notation "iAaccIntro" "with" constr(sel) :=
  iStartProof; lazymatch goal with
  | |- envs_entails _ (@atomic_acc ?Σ ?H ?TA ?TB ?Wo ?Wi ?α ?P ?β ?Φ) =>
    iApply (@aacc_intro Σ H TA TB Wo Wi α P β Φ with sel);
    first try world_solver; last iSplit
  | _ => fail "iAaccIntro: Goal is not an atomic accessor"
  end.

(* From here on, prevent TC search from implicitly unfolding these. *)
Global Typeclasses Opaque atomic_acc atomic_update.

(* Notation for logically atomic Hoare triples. *)
Definition atomic_ewp `{!mirisGS peff_lang Σ} {TA TB TP : tele}
  (e: expr) (* expression *)
  (Wf : iWorld Σ) (* full world, e.g., InvEn ⊤ *)
  (* *implementation* world. Unlike the fupd version, this is the world that remains
    after opening implementation invariants. *)
  (Wi : iWorld Σ)
  (PROT : iEff Σ)
  (α: TA → iProp Σ) (* atomic pre-condition *)
  (β: TA → TB → iProp Σ) (* atomic post-condition *)
  (POST: TA → TB → TP → option (iProp Σ)) (* non-atomic post-condition *)
  (f: TA → TB → TP → val) (* Turn the return data into the return value *)
  : iProp Σ :=
    ∀ Ψ (Φ : val → iProp Σ) `(!TCEffLe PROT Ψ),
      atomic_update Wi ⊥ α β (λ.. x y, ∀.. z, POST x y z -∗? Φ (f x y z)) -∗
      EWP e @ Wf <| Ψ |> {{ Φ }}.

Notation "'<<{' ∀∀ x1 .. xn , α '}>>' e @ Wf , Wi <| Ψ | > '<<{' ∃∃ y1 .. yn , β '|' z1 .. zn , 'RET' v ; POST '}>>'" :=
(* The way to read the [tele_app foo] here is that they convert the n-ary
function [foo] into a unary function taking a telescope as the argument. *)
  (atomic_ewp (TA:=TeleS (λ x1, .. (TeleS (λ xn, TeleO)) .. ))
             (TB:=TeleS (λ y1, .. (TeleS (λ yn, TeleO)) .. ))
             (TP:=TeleS (λ z1, .. (TeleS (λ zn, TeleO)) .. ))
             e%E
             Wf Wi Ψ
             (tele_app $ λ x1, .. (λ xn, α%I) ..)
             (tele_app $ λ x1, .. (λ xn,
                         tele_app $ λ y1, .. (λ yn, β%I) ..
                        ) .. )
             (tele_app $ λ x1, .. (λ xn,
                         tele_app $ λ y1, .. (λ yn,
                                   tele_app $ λ z1, .. (λ zn, Some POST%I) ..
                                  ) ..
                        ) .. )
             (tele_app $ λ x1, .. (λ xn,
                         tele_app $ λ y1, .. (λ yn,
                                   tele_app $ λ z1, .. (λ zn, v%V) ..
                                  ) ..
                        ) .. )
  )
  (at level 20, Wf, Wi, Ψ, β, α, v, POST at level 200, x1 binder, xn binder, y1 binder, yn binder, z1 binder, zn binder,
   format "'[hv' '<<{'  '[' ∀∀  x1  ..  xn ,  '/' α  ']' '}>>'  '/  ' e  @  Wf ,  Wi  <|  Ψ  | >  '/' '<<{'  '[' ∃∃  y1  ..  yn ,  '/' β  '|'  '/' z1  ..  zn ,  RET  v ;  '/' POST  ']' '}>>' ']'")
  : bi_scope.

(* No RET binders *)
Notation "'<<{' ∀∀ x1 .. xn , α '}>>' e @ Wf , Wi <| Ψ | > '<<{' ∃∃ y1 .. yn , β '|' 'RET' v ; POST '}>>'" :=
  (atomic_ewp (TA:=TeleS (λ x1, .. (TeleS (λ xn, TeleO)) .. ))
             (TB:=TeleS (λ y1, .. (TeleS (λ yn, TeleO)) .. ))
             (TP:=TeleO)
             e%E
             Wf Wi Ψ
             (tele_app $ λ x1, .. (λ xn, α%I) ..)
             (tele_app $ λ x1, .. (λ xn,
                         tele_app $ λ y1, .. (λ yn, β%I) ..
                        ) .. )
             (tele_app $ λ x1, .. (λ xn,
                         tele_app $ λ y1, .. (λ yn, tele_app $ Some POST%I) ..
                        ) .. )
             (tele_app $ λ x1, .. (λ xn,
                         tele_app $ λ y1, .. (λ yn, tele_app $ v%V) ..
                        ) .. )
  )
  (at level 20, Wf, Wi, Ψ, β, α, v, POST at level 200, x1 binder, xn binder, y1 binder, yn binder,
   format "'[hv' '<<{'  '[' ∀∀  x1  ..  xn ,  '/' α  ']' '}>>'  '/  ' e  @  Wf ,  Wi  <|  Ψ  | >  '/' '<<{'  '[' ∃∃  y1  ..  yn ,  '/' β  '|'  '/' RET  v ;  '/' POST  ']' '}>>' ']'")
  : bi_scope.

(* No ∃∃ binders, no RET binders *)
Notation "'<<{' ∀∀ x1 .. xn , α '}>>' e @ Wf , Wi <| Ψ | > '<<{' β '|' 'RET' v ; POST '}>>'" :=
  (atomic_ewp (TA:=TeleS (λ x1, .. (TeleS (λ xn, TeleO)) .. ))
             (TB:=TeleO)
             (TP:=TeleO)
             e%E
             Wf Wi Ψ
             (tele_app $ λ x1, .. (λ xn, α%I) ..)
             (tele_app $ λ x1, .. (λ xn, tele_app β%I) .. )
             (tele_app $ λ x1, .. (λ xn,
                         tele_app $ tele_app $ Some POST%I
                        ) .. )
             (tele_app $ λ x1, .. (λ xn,
                         tele_app $ tele_app $ v%V
                        ) .. )
  )
  (at level 20, Wf, Wi, Ψ, β, α, v, POST at level 200, x1 binder, xn binder,
   format "'[hv' '<<{'  '[' ∀∀  x1  ..  xn ,  '/' α  ']' '}>>'  '/  ' e  @  Wf ,  Wi  <|  Ψ  | >  '/' '<<{'  '[' β  '|'  '/' RET  v ;  '/' POST  ']' '}>>' ']'")
  : bi_scope.

(* No ∀∀ binders, no RET binders *)
Notation "'<<{' α '}>>' e @ Wf , Wi <| Ψ | > '<<{' ∃∃ y1 .. yn , β '|' 'RET' v ; POST '}>>'" :=
  (atomic_ewp (TA:=TeleO)
             (TB:=TeleS (λ y1, .. (TeleS (λ yn, TeleO)) .. ))
             (TP:=TeleO)
             e%E
             Wf Wi Ψ
             (tele_app $ α%I)
             (tele_app $ tele_app $ λ y1, .. (λ yn, β%I) .. )
             (tele_app $ tele_app $ λ y1, .. (λ yn, tele_app $ Some POST%I) .. )
             (tele_app $ tele_app $ λ y1, .. (λ yn, tele_app $ v%V) .. )
  )
  (at level 20, Wf, Wi, Ψ, β, α, v, POST at level 200, y1 binder, yn binder,
   format "'[hv' '<<{'  '[' α  ']' '}>>'  '/  ' e  @  Wf ,  Wi  <|  Ψ  | >  '/' '<<{'  '[' ∃∃  y1  ..  yn ,  '/' β  '|'  '/' RET  v ;  '/' POST  ']' '}>>' ']'")
  : bi_scope.

(* No ∀∀ binders, no ∃∃ binders, no RET binders *)
Notation "'<<{' α '}>>' e @ Wf , Wi <| Ψ | > '<<{' β '|' 'RET' v ; POST '}>>'" :=
  (atomic_ewp (TA:=TeleO)
             (TB:=TeleO)
             (TP:=TeleO)
             e%E
             Wf Wi Ψ
             (tele_app $ α%I)
             (tele_app $ tele_app β%I)
             (tele_app $ tele_app $ tele_app $ Some POST%I)
             (tele_app $ tele_app $ tele_app $ v%V)
  )
  (at level 20, Wf, Wi, Ψ, β, α, v, POST at level 200,
   format "'[hv' '<<{'  '[' α  ']' '}>>'  '/  ' e  @  Wf ,  Wi  <|  Ψ  | >  '/' '<<{'  '[' β  '|'  '/' RET  v ;  '/' POST  ']' '}>>' ']'")
  : bi_scope.

(* No RET binders, no POST *)
Notation "'<<{' ∀∀ x1 .. xn , α '}>>' e @ Wf , Wi <| Ψ | > '<<{' ∃∃ y1 .. yn , β '|' 'RET' v '}>>'" :=
  (atomic_ewp (TA:=TeleS (λ x1, .. (TeleS (λ xn, TeleO)) .. ))
             (TB:=TeleS (λ y1, .. (TeleS (λ yn, TeleO)) .. ))
             (TP:=TeleO)
             e%E
             Wf Wi Ψ
             (tele_app $ λ x1, .. (λ xn, α%I) ..)
             (tele_app $ λ x1, .. (λ xn,
                         tele_app $ λ y1, .. (λ yn, β%I) ..
                        ) .. )
             (tele_app $ λ x1, .. (λ xn,
                         tele_app $ λ y1, .. (λ yn, tele_app None) ..
                        ) .. )
             (tele_app $ λ x1, .. (λ xn,
                         tele_app $ λ y1, .. (λ yn, tele_app v%V) ..
                        ) .. )
  )
  (at level 20, Wf, Wi, Ψ, β, α, v at level 200, x1 binder, xn binder, y1 binder, yn binder,
   format "'[hv' '<<{'  '[' ∀∀  x1  ..  xn ,  '/' α  ']' '}>>'  '/  ' e  @  Wf ,  Wi  <|  Ψ  | >  '/' '<<{'  '[' ∃∃  y1  ..  yn ,  '/' β  '|'  '/' RET  v  ']' '}>>' ']'")
  : bi_scope.

(* No ∃∃ binders, no RET binders, no POST *)
Notation "'<<{' ∀∀ x1 .. xn , α '}>>' e @ Wf , Wi <| Ψ | > '<<{' β '|' 'RET' v '}>>'" :=
  (atomic_ewp (TA:=TeleS (λ x1, .. (TeleS (λ xn, TeleO)) .. ))
             (TB:=TeleO)
             (TP:=TeleO)
             e%E
             Wf Wi Ψ
             (tele_app $ λ x1, .. (λ xn, α%I) ..)
             (tele_app $ λ x1, .. (λ xn, tele_app β%I) .. )
             (tele_app $ λ x1, .. (λ xn, tele_app $ tele_app None) .. )
             (tele_app $ λ x1, .. (λ xn, tele_app $ tele_app v%V) .. )
  )
  (at level 20, Wf, Wi, Ψ, β, α, v at level 200, x1 binder, xn binder,
   format "'[hv' '<<{'  '[' ∀∀  x1  ..  xn ,  '/' α  ']' '}>>'  '/  ' e  @  Wf ,  Wi  <|  Ψ  | >  '/' '<<{'  '[' β  '|'  '/' RET  v  ']' '}>>' ']'")
  : bi_scope.

(* No ∀∀ binders, no RET binders, no POST *)
Notation "'<<{' α '}>>' e @ Wf , Wi <| Ψ | > '<<{' ∃∃ y1 .. yn , β '|' 'RET' v '}>>'" :=
  (atomic_ewp (TA:=TeleO)
             (TB:=TeleS (λ y1, .. (TeleS (λ yn, TeleO)) .. ))
             (TP:=TeleO)
             e%E
             Wf Wi Ψ
             (tele_app α%I)
             (tele_app $ tele_app $ λ y1, .. (λ yn, β%I) .. )
             (tele_app $ tele_app $ λ y1, .. (λ yn, tele_app None) .. )
             (tele_app $ tele_app $ λ y1, .. (λ yn, tele_app v%V) .. )
  )
  (at level 20, Wf, Wi, Ψ, β, α, v at level 200, y1 binder, yn binder,
   format "'[hv' '<<{'  '[' α  ']' '}>>'  '/  ' e  @  Wf ,  Wi  <|  Ψ  | >  '/' '<<{'  '[' ∃∃  y1  ..  yn ,  '/' β  '|'  '/' RET  v  ']' '}>>' ']'")
  : bi_scope.

(* No ∀∀ binders, no ∃∃ binders, no RET binders, no POST *)
Notation "'<<{' α '}>>' e @ Wf , Wi <| Ψ | > '<<{' β '|' 'RET' v '}>>'" :=
  (atomic_ewp (TA:=TeleO)
             (TB:=TeleO)
             (TP:=TeleO)
             e%E
             Wf Wi Ψ
             (tele_app α%I)
             (tele_app $ tele_app β%I)
             (tele_app $ tele_app $ tele_app None)
             (tele_app $ tele_app $ tele_app v%V)
  )
  (at level 20, Wf, Wi, Ψ, β, α, v at level 200,
   format "'[hv' '<<{'  '[' α  ']' '}>>'  '/  ' e  @  Wf ,  Wi  <|  Ψ  | >  '/' '<<{'  '[' β  '|'  '/' RET  v  ']' '}>>' ']'")
  : bi_scope.

(** Theory *)
Section lemmas.
  Context `{!mirisGS peff_lang Σ} {TA TB TP : tele}.
  Notation iProp := (iProp Σ).
  Implicit Types (α : TA → iProp) (β : TA → TB → iProp) (POST : TA → TB → TP → option iProp) (f : TA → TB → TP → val).

  (* Atomic triples imply sequential triples. *)
  Lemma atomic_ewp_seq e Wf Wi Ψ α β POST f :
    atomic_ewp e Wf Wi Ψ α β POST f -∗
    ∀ Φ, ∀.. x, α x -∗ (∀.. y, β x y -∗ ∀.. z, POST x y z -∗? Φ (f x y z)) -∗ EWP e @ Wf <| Ψ |> {{ Φ }}.
  Proof.
    iIntros "Hwp" (Φ x) "Hα HΦ".
    iApply (ewp_frame_wand with "HΦ"). iApply "Hwp". { iPureIntro. apply _. }
    iAuIntro. iAaccIntro with "Hα"; first by eauto. iIntros (y) "Hβ !>".
    (* FIXME: Using ssreflect rewrite does not work, see Coq bug #7773. *)
    rewrite ->!tele_app_bind. iIntros (z) "Hpost HΦ". iApply ("HΦ" with "Hβ Hpost").
  Qed.

  (** This version matches the Texan triple, i.e., with a later in front of the
  [(∀.. y, β x y -∗ Φ (f x y))]. *)
  Lemma atomic_ewp_seq_step e Wf Wi Ψ α β POST f :
    TCEq (to_val e) None → TCEq (to_eff e) None →
    atomic_ewp e Wf Wi Ψ α β POST f -∗
    ∀ Φ, ∀.. x, α x -∗ ▷ (∀.. y, β x y -∗ ∀.. z, POST x y z -∗? Φ (f x y z)) -∗ EWP e @ Wf <| Ψ |> {{ Φ }}.
  Proof.
    iIntros (??) "H"; iIntros (Φ x) "Hα HΦ".
    iApply (ewp_step_wupd Wf Wf (∀.. y : TB, _)
      with "[$HΦ //]").
    iApply (atomic_ewp_seq with "H Hα").
    iIntros "%y Hβ %z Hpost HΦ". iApply ("HΦ" with "Hβ Hpost").
  Qed.

  (* Sequential triples with the world [⊥] are atomic. *)
  Lemma atomic_seq_ewp_atomic e Wf Wi PROT α β POST f :
    Wi ⊑ Wf →
    (∀ Ψ Φ `(!TCEffLe PROT Ψ), ∀.. x, α x -∗ (∀.. y, β x y -∗ ∀.. z, POST x y z -∗? Φ (f x y z)) -∗ EWP e <| Ψ |> {{ Φ }}) -∗
    atomic_ewp e Wf Wi PROT α β POST f.
  Proof.
    iIntros (Hwle) "Hwp %Ψ %Φ % AU".
    iApply (ewp_wupd ⊥). iMod "AU" as (x) "[Hα [_ Hclose]]".
    iApply ("Hwp" $! Ψ with "Hα"). iIntros "%y Hβ %z Hpost".
    iMod ("Hclose" with "Hβ") as "HΦ".
    rewrite ->!tele_app_bind. iApply "HΦ". done.
  Qed.

  (** Sequential triples with a persistent precondition and no initial quantifier
  are atomic. *)
  Lemma persistent_seq_ewp_atomic e Wf Wi PROT (α : [tele] → iProp) (β : [tele] → TB → iProp)
      (POST : [tele] → TB → TP → option iProp) (f : [tele] → TB → TP → val)
      {HP : Persistent (α [tele_arg])} :
    Wi ⊑ Wf →
    (∀ Ψ Φ `(!TCEffLe PROT Ψ), α [tele_arg] -∗ (∀.. y, β [tele_arg] y -∗ ∀.. z, POST [tele_arg] y z -∗? Φ (f [tele_arg] y z)) -∗ EWP e @ Wf <| Ψ |> {{ Φ }}) -∗
    atomic_ewp e Wf Wi PROT α β POST f.
  Proof.
    simpl in HP. iIntros (Hwle)  "Hwp %Ψ %Φ % HΦ". iApply wupd_ewp.
    iMod ("HΦ") as "[#Hα [Hclose _]]". iMod ("Hclose" with "Hα") as "HΦ".
    iApply ewp_wupd. iApply ("Hwp" $! Ψ with "Hα"). iIntros "!> %y Hβ %z Hpost".
    iMod ("HΦ") as "[_ [_ Hclose]]". iMod ("Hclose" with "Hβ") as "HΦ".
    (* FIXME: Using ssreflect rewrite does not work, see Coq bug #7773. *)
    rewrite ->!tele_app_bind. iApply "HΦ". done.
  Qed.

  Lemma atomic_ewp_world_weaken e Wf Wi1 Wi2 Ψ α β POST f :
    Wi2 ⊑ Wi1 → atomic_ewp e Wf Wi1 Ψ α β POST f -∗ atomic_ewp e Wf Wi2 Ψ α β POST f.
  Proof.
    iIntros (HW) "Hwp". iIntros (? Φ ?) "AU". iApply "Hwp"; first (iPureIntro; apply _).
    iApply atomic_update_mask_weaken; done.
  Qed.
End lemmas.
