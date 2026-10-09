(* This file is originally part of ReLoC (logic/model.v), and it has been
   modified for Ficus.

   Copyright: ReLoC developers and contributors
   Copyright (C) 2025-2026 Zichen Zhang, Simon Oddershede Gregersen,
   and Joseph Tassarotti
   SPDX-License-Identifier: BSD-3-Clause OR LGPL-3.0-or-later *)

From iris.proofmode Require Import ltac_tactics.
From ficus.language.effects.impl Require Import thread_state.
From iris.program_logic Require Export weakestpre.
From ficus.program_logic Require Export weakest_precondition protocols basic_reasoning_rules state_reasoning.
From ficus.language.worlds Require Import invariants.
From ficus.rel_logic Require Export spec_gen.
From ficus.rel_logic.effects Require Export spec_distr.

(** Semantic interpretation of types *)
Record lrel Σ := LRel {
  lrel_car :> val → val → iProp Σ;
  lrel_persistent v1 v2 : Persistent (lrel_car v1 v2)
}.
Arguments LRel {_} _%_I {_}.
Arguments lrel_car {_} _ _ _ : simpl never.
Declare Scope lrel_scope.
Bind Scope lrel_scope with lrel.
Delimit Scope lrel_scope with lrel.
Global Existing Instance lrel_persistent.

(** The COFE structure on semantic types *)
Section lrel_ofe.
  Context `{Σ : gFunctors}.

  Global Instance lrel_equiv : Equiv (lrel Σ) := λ A B, ∀ w1 w2, A w1 w2 ≡ B w1 w2.
  Global Instance lrel_dist : Dist (lrel Σ) := λ n A B, ∀ w1 w2, A w1 w2 ≡{n}≡ B w1 w2.
  Lemma lrel_ofe_mixin : OfeMixin (lrel Σ).
  Proof. by apply (iso_ofe_mixin (lrel_car : lrel Σ → (val -d> val -d> iPropO Σ))). Qed.
  Canonical Structure lrelC := Ofe (lrel Σ) lrel_ofe_mixin.

  Global Instance lrel_cofe : Cofe lrelC.
  Proof.
    apply (iso_cofe_subtype' (λ A : val -d> val -d> iPropO Σ,
      ∀ w1 w2, Persistent (A w1 w2)) (@LRel _) lrel_car)=>//.
    - apply _.
    - apply limit_preserving_forall=> w1.
      apply limit_preserving_forall=> w2.
      apply bi.limit_preserving_Persistent.
      intros n P Q HPQ. apply (HPQ w1 w2).
  Qed.

  Global Instance lrel_inhabited : Inhabited (lrel Σ) := populate (LRel inhabitant).

  Global Instance lrel_car_ne n : Proper (dist n ==> (=) ==> (=) ==> dist n) lrel_car.
  Proof. by intros A A' ? w1 w2 <- ? ? <-. Qed.
  Global Instance lrel_car_proper : Proper ((≡) ==> (=) ==> (=) ==> (≡)) lrel_car.
  Proof.
    intros ?? H ?? -> ?? ->.
    apply equiv_dist => n.
    setoid_rewrite equiv_dist in H.
    rewrite H //.
  Qed.
End lrel_ofe.

Arguments lrelC : clear implicits.
Set Primitive Projections.

Class relocGS Σ := {
  relocGS_stateE :: stateE Σ;

  (* LHS *)
  relocGS_heapGS :: heapGS Σ;
  relocGS_invES :: invES Σ;
  relocGS_netES :: netES Σ;

  (* RHS *)
  relocGS_spec : expr → iProp Σ;
  relocGS_spec_gname : gname;
  relocGS_specGS :: spec_gen relocGS_spec;
  relocGS_spec_nodeGS :: spec_nodeG Σ;
  relocGS_spec_netES :: spec_netES Σ;
}.

Class relocGpreS Σ := {
  relocGpreS_stateE :: stateE Σ;
  relocGpreS_heapGpreS :: heapGpreS Σ;
  relocGpreS_invEpreS :: invEpreS Σ;
  relocGpreS_netEpreS :: netEpreS Σ;
  relocGpreS_spec_nodeG :: spec_nodeG Σ;
}.

Notation spec_node_prot ts := (spec_node_prot relocGS_spec_gname ts).
Notation SPEC_DISTR := (SPEC_DISTR relocGS_spec_gname).
Notation W_DISTR_CTX := (W_DISTR_CTX relocGS_spec_gname).

Definition relocΣ : gFunctors := #[stateEΣ;heapΣ;spec_nodeΣ;invEΣ;netEΣ].

#[global] Instance subG_relocΣ {Σ} : subG relocΣ Σ → relocGpreS Σ.
Proof. solve_inG. Qed.

Notation "a n↦ₛ M" := (@net_pointsto _ spec_netES_netES a M) (at level 20) : bi_scope.
Notation "a n↦ₛˡᵇ M" := (@net_lowerbound _ spec_netES_netES a M) (at level 20) : bi_scope.

Section semtypes.
  Context `{!relocGS Σ}.

  Implicit Types e : expr.
  Implicit Types E : coPset.
  Implicit Types A B : lrel Σ.

  Definition refines_def (E : coPset) (e e' : expr) (W : iWorld Σ) (A : lrel Σ) : iProp Σ :=
    (∀ K `(NeutralEctx K) ts,
        spec_node_prot ts (fill K e') (W_DISTR_CTX W) (SPEC_DISTR (is_main ts)) -∗
        EWP e @ InvEn E <+> W_DISTR_CTX W <| DISTR (InvEn ⊤<+>W_DISTR_CTX W) (is_main ts) |>
        {{ v, ∃ v', spec_node_prot ts (fill K (of_val v')) (W_DISTR_CTX W) (SPEC_DISTR (is_main ts)) ∗ A v v' }})%I.

  Definition refines_aux : seal refines_def. Proof. by eexists. Qed.
  Definition refines := unseal refines_aux.
  Definition refines_eq : refines = refines_def :=
    seal_eq refines_aux.

  Global Instance refines_ne E e1 e2 n :
    Proper (dist n ==> dist n ==> dist n) (refines E e1 e2).
  Proof.
    rewrite refines_eq /refines_def. intros ??? ???.
    rewrite /W_DISTR_CTX.
    do 7 f_equiv.
    - solve_proper.
    - apply ewp_ne; solve_proper.
  Qed.

  Global Instance refines_proper E e1 e2 :
    Proper ((≡) ==> (≡) ==> (≡)) (refines E e1 e2).
  Proof.
    intros ?? H0 ?? H1.
    apply equiv_dist => n.
    setoid_rewrite equiv_dist in H0. rewrite H0.
    setoid_rewrite equiv_dist in H1. rewrite H1.
    done.
  Qed.

  Definition lrel_unit : lrel Σ := LRel (λ w1 w2, ⌜ w1 = #() ∧ w2 = #() ⌝%I).
  Definition lrel_bool : lrel Σ := LRel (λ w1 w2, ∃ b : bool, ⌜ w1 = #b ∧ w2 = #b ⌝)%I.
  Definition lrel_int : lrel Σ := LRel (λ w1 w2, ∃ n : Z, ⌜ w1 = #n ∧ w2 = #n ⌝)%I.

  Definition lrel_arr (A1 A2 : lrel Σ) W : lrel Σ := LRel (λ w1 w2,
    □ ∀ v1 v2, A1 v1 v2 -∗ refines ⊤ (App w1 v1) (App w2 v2) W A2)%I.

  Definition lrel_prod (A B : lrel Σ) : lrel Σ := LRel (λ w1 w2,
    ∃ v1 v2 v1' v2', ⌜w1 = (v1,v1')%V⌝ ∧ ⌜w2 = (v2,v2')%V⌝ ∧ A v1 v2 ∗ B v1' v2')%I.

  Definition lrel_sum (A B : lrel Σ) : lrel Σ := LRel (λ w1 w2,
    ∃ v1 v2, (⌜w1 = InjLV v1⌝ ∧ ⌜w2 = InjLV v2⌝ ∧ A v1 v2)
          ∨  (⌜w1 = InjRV v1⌝ ∧ ⌜w2 = InjRV v2⌝ ∧ B v1 v2))%I.

  Definition lrel_rec1 (C : lrelC Σ -n> lrelC Σ) (rec : lrel Σ) : lrel Σ :=
    LRel (λ w1 w2, ▷ C rec w1 w2)%I.
  Global Instance lrel_rec1_contractive C : Contractive (lrel_rec1 C).
  Proof.
    intros n. intros P Q HPQ.
    unfold lrel_rec1. intros w1 w2. rewrite {1 4}/lrel_car /=.
    f_contractive. f_equiv. by apply C.
  Qed.

  Definition lrel_rec (C : lrelC Σ -n> lrelC Σ) : lrel Σ := fixpoint (lrel_rec1 C).

  Definition lrel_exists (C : lrel Σ → lrel Σ) : lrel Σ := LRel (λ w1 w2,
    ∃ A, C A w1 w2)%I.

  Definition lrel_forall W (C : lrel Σ → lrel Σ) : lrel Σ := LRel (λ w1 w2,
    ∀ A : lrel Σ, (lrel_arr lrel_unit (C A) W) w1 w2)%I.

  Definition lrel_true : lrel Σ := LRel (λ w1 w2, True)%I.

  Definition lrel_addr_inv_pre (lrel_addr_inv : ZO -d> iPropO Σ) : ZO -d> iPropO Σ :=
    λ a, inv (nroot .@ "net" .@ a) (∃ M, a n↦ M ∗ a n↦ₛ M ∗
    [∗ set] '(from,to,msg) ∈ M, lrel_addr_inv from ∗ lrel_addr_inv to).

  Local Instance lrel_addr_inv_contractive : Contractive lrel_addr_inv_pre.
  Proof.
    rewrite /lrel_addr_inv_pre => n lrel_addr_inv lrel_addr_inv' Hn a.
    f_contractive. repeat f_equiv.
  Qed.

  Definition lrel_addr_inv_def := fixpoint lrel_addr_inv_pre.
  Local Definition lrel_addr_inv_aux : seal lrel_addr_inv_def. by eexists. Qed.
  Definition lrel_addr_inv := lrel_addr_inv_aux.(unseal).
  Definition lrel_addr_inv_eq : lrel_addr_inv = lrel_addr_inv_def := lrel_addr_inv_aux.(seal_eq).

  Global Instance lrel_addr_inv_ne : NonExpansive lrel_addr_inv.
  Proof. solve_proper. Qed.
  Global Instance lrel_addr_inv_proper : Proper ((≡)==>(≡)) lrel_addr_inv.
  Proof. apply: ne_proper. Qed.

  Lemma lrel_addr_inv_unfold a : lrel_addr_inv a ≡
    inv (nroot .@ "net" .@ a) (∃ M, a n↦ M ∗ a n↦ₛ M ∗
    [∗ set] '(from,to,msg) ∈ M, lrel_addr_inv from ∗ lrel_addr_inv to).
  Proof.
    rewrite lrel_addr_inv_eq /lrel_addr_inv_def.
    apply (fixpoint_unfold lrel_addr_inv_pre).
  Qed.

  Global Instance lrel_addr_inv_persistent a : Persistent (lrel_addr_inv a).
  Proof. rewrite lrel_addr_inv_unfold. apply _. Qed.

  Definition lrel_addr : lrel Σ := LRel (λ w1 w2,
  ∃ l: Z, ⌜w1 = #l⌝ ∧ ⌜w2 = #l⌝ ∧ lrel_addr_inv l)%I.

  (** The lrel constructors are non-expansive *)
  Global Instance lrel_prod_ne n : Proper (dist n ==> dist n ==> dist n) lrel_prod.
  Proof. solve_proper. Qed.

  Global Instance lrel_sum_ne n : Proper (dist n ==> dist n ==> dist n) lrel_sum.
  Proof. solve_proper. Qed.

  Global Instance lrel_arr_ne n :
    Proper (dist n ==> dist n ==> dist n ==> dist n) lrel_arr.
  Proof.
    rewrite /lrel_arr.
    intros ??? ??? ??? ??.
    rewrite /lrel_car. do 6 f_equiv; [done|].
    by apply refines_ne.
  Qed.

  Global Instance lrel_rec_ne n : Proper (dist n ==> dist n)
       (lrel_rec : (lrelC Σ -n> lrelC Σ) -> lrelC Σ).
  Proof.
    intros F F' HF.
    unfold lrel_rec, lrel_car.
    apply fixpoint_ne=> X w1 w2.
    unfold lrel_rec1, lrel_car. cbn.
    f_equiv.
    apply lrel_car_ne; eauto.
  Qed.

  Lemma lrel_rec_unfold (C : lrelC Σ -n> lrelC Σ) : lrel_rec C ≡ lrel_rec1 C (lrel_rec C).
  Proof. apply fixpoint_unfold. Qed.

End semtypes.

(* With world *)

Notation "'REL' e1 '<<' e2 '@' ⟨ W ⟩ E ':' A" :=
  (refines E e1%E e2%E W%iworld A%lrel)
  (at level 100, E at next level, e1, e2 at next level,
   A at level 200,
   format "'[hv' 'REL'  e1  '/' '<<'  '/  ' e2  '@'  ⟨ W ⟩  E  :  A ']'").

Notation "'REL' e1 '<<' e2 '@' ⟨ W ⟩  ':' A" :=
  (refines ⊤ e1%E e2%E W%iworld A%lrel)
  (at level 100, e1, e2 at next level,
   A at level 200,
   format "'[hv' 'REL'  e1  '/' '<<'  '/  ' e2  '@'  ⟨ W ⟩  :  A ']'").

(* Without world *)

Notation "'REL' e1 '<<' e2 '@' E ':' A" :=
  (refines E e1%E e2%E ⊥ A%lrel)
  (at level 100, E at next level, e1, e2 at next level,
   A at level 200,
   format "'[hv' 'REL'  e1  '/' '<<'  '/  ' e2  '@'  E  :  A ']'").

Notation "'REL' e1 '<<' e2 ':' A" :=
  (refines ⊤ e1%E e2%E ⊥ A%lrel)
  (at level 100, e1, e2 at next level,
   A at level 200,
   format "'[hv' 'REL'  e1  '/' '<<'  '/  ' e2  :  A ']'").

Section monadic.
  Context `{!relocGS Σ}.
  Implicit Types e : expr.

  Lemma refines_bind K `{NeutralEctx K} K' `{NeutralEctx K'} W E A A' e e' :
    (REL e << e' @ ⟨W⟩ E : A) -∗
    (∀ v v', A v v' -∗
      REL fill K (of_val v) << (fill K' (of_val v')) @ ⟨W⟩ E : A') -∗
    REL fill K e << fill K' e' @ ⟨W⟩ E : A'.
  Proof.
    iIntros "Hm Hf".
    rewrite refines_eq /refines_def.
    iIntros (K'' ??) "Hs".
    rewrite -fill_app.
    iSpecialize ("Hm" with "[] Hs").
    { iPureIntro; apply _. }
    iApply (ewp_bind K); [done|].
    iApply (ewp_wand with "Hm").
    iIntros (v). iDestruct 1 as (v') "(Hj & HA)".
    rewrite fill_app.
    iSpecialize ("Hf" with "HA").
    iApply ("Hf" with " Hj").
  Qed.

  Lemma refines_ret W E e1 e2 v1 v2 (A : lrel Σ) :
    IntoVal e1 v1 →
    IntoVal e2 v2 →
    A v1 v2 -∗ REL e1 << e2 @ ⟨W⟩ E : A.
  Proof.
    rewrite /IntoVal.
    iIntros (<-<-) "HA".
    rewrite refines_eq /refines_def.
    iIntros (K ??) "Hs /=".
    iApply ewp_value. iExists _. by iFrame.
  Qed.

End monadic.
