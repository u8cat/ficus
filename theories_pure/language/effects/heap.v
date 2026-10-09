(* heap.v: indexed mutable states *)
(* This file is part of Ficus. The points-to and proofmode sections of this
   file are adapted from Iris (heap_lang/primitive_laws.v,
   heap_lang/proofmode.v).

   Copyright: Iris developers and contributors
   Copyright (C) 2024-2026 Zichen Zhang, Simon Oddershede Gregersen,
   and Joseph Tassarotti
   SPDX-License-Identifier: BSD-3-Clause OR LGPL-3.0-or-later *)

From iris.proofmode Require Import coq_tactics base ltac_tactics classes.
From iris.bi.lib Require Import fractional.
From iris.base_logic Require Export gen_heap.
From pureficus.program_logic Require Import reasoning_rules.
From pureficus.language.effects Require Import state.

Definition EFF_ALLOC:   Z := 0x89235913.
Definition EFF_FREE:    Z := 0x772376d0.
Definition EFF_LOAD:    Z := 0xf5d84a26.
Definition EFF_STORE:   Z := 0xdc51be8a.

(* ========================================================================== *)
(** * Implementation. *)

Definition Alloc: val := λ: "init", do: (#EFF_ALLOC, "init").
Definition Free: val := λ: "l", do: (#EFF_FREE, "l").
Definition Load: val := λ: "l", do: (#EFF_LOAD, "l").
Definition Store: val := λ: "l" "v", do: (#EFF_STORE, ("l","v")).

(* -------------------------------------------------------------------------- *)
(** Notations. *)
Notation "! e" := (Load e%E) (at level 9, right associativity, format "! e") : expr_scope.
Notation "'ref' e" := (Alloc e%E) (at level 10) : expr_scope.
(* The unicode ← is already part of the notation "_ ← _; _" for bind. *)
Notation "e1 <- e2" := (Store e1%E e2%E) (at level 80) : expr_scope.

(* ========================================================================== *)
(** * Protocol. *)

Notation heapEpreS := (gen_heapGpreS Z (option val)) (only parsing).
Notation heapES := (gen_heapGS Z (option val)) (only parsing).
Notation heapEΣ := (gen_heapΣ Z (option val)) (only parsing).

Local Definition pointsto_def `{heapES Σ} (l : Z) (dq : dfrac) (v : val) : iProp Σ :=
  pointsto l dq (Some v).
Local Definition pointsto_aux : seal (@pointsto_def). Proof. by eexists. Qed.
Definition pointsto := pointsto_aux.(unseal).
Local Definition pointsto_unseal :
  @pointsto = @pointsto_def := pointsto_aux.(seal_eq).
Global Arguments pointsto {Σ _}.

Notation "l ↦ dq v" := (pointsto l dq v)
  (at level 20, dq custom dfrac at level 1, format "l  ↦ dq  v") : bi_scope.

Section pointsto_rules.
  Context `{!heapES Σ}.
  Implicit Types P Q : iProp Σ.
  Implicit Types Φ Ψ : val → iProp Σ.
  Implicit Types v : val.
  Implicit Types l : Z.

  Global Instance pointsto_timeless l dq v : Timeless (l ↦{dq} v).
  Proof. rewrite pointsto_unseal. apply _. Qed.
  Global Instance pointsto_fractional l v : Fractional (λ q, l ↦{#q} v)%I.
  Proof. rewrite pointsto_unseal. apply _. Qed.
  Global Instance pointsto_as_fractional l q v :
    AsFractional (l ↦{#q} v) (λ q, l ↦{#q} v)%I q.
  Proof. rewrite pointsto_unseal. apply _. Qed.
  Global Instance pointsto_persistent l v : Persistent (l ↦□ v).
  Proof. rewrite pointsto_unseal. apply _. Qed.

  Global Instance pointsto_combine_sep_gives l dq1 dq2 v1 v2 :
    CombineSepGives (l ↦{dq1} v1) (l ↦{dq2} v2) ⌜✓ (dq1 ⋅ dq2) ∧ v1 = v2⌝.
  Proof.
    rewrite pointsto_unseal /CombineSepGives. iIntros "[H1 H2]".
    iCombine "H1 H2" gives %[? [=->]]. eauto.
  Qed.

  Lemma pointsto_combine l dq1 dq2 v1 v2 :
    l ↦{dq1} v1 -∗ l ↦{dq2} v2 -∗ l ↦{dq1 ⋅ dq2} v1 ∗ ⌜v1 = v2⌝.
  Proof.
    rewrite pointsto_unseal.
    iIntros "Hl1 Hl2". by iCombine "Hl1 Hl2" as "$" gives %[_ [= ->]].
  Qed.

  Global Instance pointsto_combine_as l dq1 dq2 v1 v2 :
    CombineSepAs (l ↦{dq1} v1) (l ↦{dq2} v2) (l ↦{dq1 ⋅ dq2} v1) | 60.
    (* higher cost than the Fractional instance, which kicks in for #qs *)
  Proof.
    rewrite /CombineSepAs. iIntros "[H1 H2]".
    iDestruct (pointsto_combine with "H1 H2") as "[$ _]".
  Qed.

  Lemma pointsto_valid l dq v : l ↦{dq} v -∗ ⌜✓ dq⌝.
  Proof. rewrite pointsto_unseal. apply pointsto_valid. Qed.
  Lemma pointsto_valid_2 l dq1 dq2 v1 v2 :
    l ↦{dq1} v1 -∗ l ↦{dq2} v2 -∗ ⌜✓ (dq1 ⋅ dq2) ∧ v1 = v2⌝.
  Proof. iIntros "H1 H2". iCombine "H1 H2" gives %[? [= ?]]. done. Qed.
  Lemma pointsto_agree l dq1 dq2 v1 v2 : l ↦{dq1} v1 -∗ l ↦{dq2} v2 -∗ ⌜v1 = v2⌝.
  Proof. iIntros "H1 H2". iCombine "H1 H2" gives %[_ [= ?]]. done. Qed.

  Lemma pointsto_frac_ne l1 l2 dq1 dq2 v1 v2 :
    ¬ ✓(dq1 ⋅ dq2) → l1 ↦{dq1} v1 -∗ l2 ↦{dq2} v2 -∗ ⌜l1 ≠ l2⌝.
  Proof. rewrite pointsto_unseal. apply pointsto_frac_ne. Qed.
  Lemma pointsto_ne l1 l2 dq2 v1 v2 : l1 ↦ v1 -∗ l2 ↦{dq2} v2 -∗ ⌜l1 ≠ l2⌝.
  Proof. rewrite pointsto_unseal. apply pointsto_ne. Qed.

  Lemma pointsto_persist l dq v : l ↦{dq} v ==∗ l ↦□ v.
  Proof. rewrite pointsto_unseal. apply pointsto_persist. Qed.
  Lemma pointsto_unpersist l v : l ↦□ v ==∗ ∃ q, l ↦{#q} v.
  Proof. rewrite pointsto_unseal. apply pointsto_unpersist. Qed.

  Global Instance frame_pointsto p l v q1 q2 q :
    FrameFractionalQp q1 q2 q →
    Frame p (l ↦{#q1} v) (l ↦{#q2} v) (l ↦{#q} v) | 5.
  Proof. apply: frame_fractional. Qed.
End pointsto_rules.

Section protocol.
Context `{!heapGS Σ, !heapES Σ}.

Definition ALLOC: iEff Σ :=
  >> x >> S! (PairV #EFF_ALLOC x) {{ True }}; << (l: Z) << R?(#l) {{ l ↦ x ∗ meta_token l ⊤ }}.

Definition FREE: iEff Σ :=
  >> (l: Z) x >> S! (PairV #EFF_FREE #l) {{ l ↦ x }}; R?(#()) {{ True }}.

Definition LOAD: iEff Σ :=
  >> (l: Z) q x >> S! (PairV #EFF_LOAD #l) {{ l ↦{q} x }}; R?(x) {{ l ↦{q} x }}.

Definition STORE: iEff Σ :=
  >> (l: Z) x y >> S! (PairV #EFF_STORE (PairV #l y)) {{ l ↦ x }}; R?(#()) {{ l ↦ y }}.

Lemma ALLOC_eq v Φ: iEff_car ALLOC v Φ ⊣⊢
  (∃ x, ⌜ v = PairV #EFF_ALLOC x ⌝ ∗ (∀ l, l ↦ x ∗ meta_token l ⊤ -∗ Φ #l)).
Proof.
  trans (∃ x, ⌜ v = PairV #EFF_ALLOC x ⌝ ∗ True ∗ (∀ l, l ↦ x ∗ meta_token l ⊤ -∗ Φ #l))%I.
  - by rewrite /ALLOC (iEff_tele_eq' [tele _] [tele _]).
  - iSplit.
    + iIntros "(%x & H1 & _ & H2)". iFrame.
    + iIntros "(%x & H1 & H2)". iFrame.
Qed.

Lemma FREE_eq v Φ: iEff_car FREE v Φ ⊣⊢
  (∃ (l: Z) x, ⌜ v = PairV #EFF_FREE #l ⌝ ∗ l ↦ x ∗ (Φ #())).
Proof.
  trans (∃ (l: Z) x, ⌜ v = PairV #EFF_FREE #l ⌝ ∗ l ↦ x ∗ (True -∗ Φ #()))%I.
  - by rewrite /FREE (iEff_tele_eq' [tele _ _] [tele]).
  - iSplit.
    + iIntros "(%l & %x &?&?& HΦ)"; iFrame. by iApply "HΦ".
    + iIntros "(%l & %x &?&?& HΦ)"; iFrame. iIntros "_ //".
Qed.

Lemma LOAD_eq v Φ: iEff_car LOAD v Φ ⊣⊢
  (∃ (l: Z) q x, ⌜ v = PairV #EFF_LOAD #l ⌝ ∗ l ↦{q} x ∗ (l ↦{q} x -∗ Φ x)).
Proof. by rewrite /LOAD (iEff_tele_eq' [tele _ _ _] [tele]). Qed.

Lemma STORE_eq v Φ: iEff_car STORE v Φ ⊣⊢
  (∃ (l: Z) x y, ⌜ v = PairV #EFF_STORE (PairV #l y) ⌝ ∗ l ↦ x ∗ (l ↦ y -∗ Φ #())).
Proof. by rewrite /STORE (iEff_tele_eq' [tele _ _ _] [tele]). Qed.

Global Instance tagged_alloc: tagged_iEff ALLOC {[EFF_ALLOC]}.
Proof.
  constructor.
  iIntros (v Φ) "H".
  rewrite ALLOC_eq.
  iDestruct "H" as (?) "[-> _]".
  by iExists _, _.
Qed.

Global Instance tagged_free: tagged_iEff FREE {[EFF_FREE]}.
Proof.
  constructor.
  iIntros (v Φ) "H".
  rewrite FREE_eq.
  iDestruct "H" as (??) "[-> _]".
  by iExists _, _.
Qed.

Global Instance tagged_load: tagged_iEff LOAD {[EFF_LOAD]}.
Proof.
  constructor.
  iIntros (v Φ) "H".
  rewrite LOAD_eq.
  iDestruct "H" as (???) "[-> _]".
  by iExists _, _.
Qed.

Global Instance tagged_store: tagged_iEff STORE {[EFF_STORE]}.
Proof.
  constructor.
  iIntros (v Φ) "H".
  rewrite STORE_eq.
  iDestruct "H" as (???) "[-> _]".
  by iExists _, _.
Qed.
End protocol.

Class heapEC `{!heapES Σ} (Ψ: iEff Σ) := {
  #[local] heapEC_ALLOC :: hasEff Ψ ALLOC;
  #[local] heapEC_LOAD :: hasEff Ψ LOAD;
  #[local] heapEC_STORE :: hasEff Ψ STORE;
}.

Class dropHeapEC `{!heapES Σ} (Ψ: iEff Σ) := {
  dropHeapEC_heap :: heapEC Ψ;
  #[local] dropHeapEC_FREE :: hasEff Ψ FREE;
}.

Global Instance heapEC_mono_effect `{!heapES Σ} Ψ1 Ψ2 `{!hasEff Ψ1 Ψ2, !heapEC Ψ2} : heapEC Ψ1.
Proof. constructor; eapply hasEff_trans; apply _. Qed.
Global Hint Cut [ _ ( _* ) heapEC_mono_effect ] : typeclass_instances.
Global Instance dropHeapEC_mono_effect `{!heapES Σ} Ψ1 Ψ2 `{!hasEff Ψ1 Ψ2, !dropHeapEC Ψ2} : dropHeapEC Ψ1.
Proof. constructor; first apply _; eapply hasEff_trans; apply _. Qed.
Global Hint Cut [ _ ( _* ) dropHeapEC_mono_effect ] : typeclass_instances.

Section client_rules.
  Context `{!heapGS Σ, !stateE Σ, !heapES Σ}.
  Variable γ: gname.
  Implicit Type Φ: val → iProp Σ.

  Lemma ewp_alloc v W1 W2 Ψ Φ :
    ▷ (|=⟨W1,⊥⟩=> iEff_car Ψ (#EFF_ALLOC, v)%V (λ r : val, |=⟨⊥,W2⟩=> Φ r)) -∗
      EWP ref v @ W1, W2 <| Ψ |> {{ Φ }}.
  Proof.
    iIntros "H". ewp_lam. ewp_pures.
    by iApply ewp_do_wupd.
  Qed.

  Lemma ewp_free (l: Z) W1 W2 Ψ Φ :
    ▷ (|=⟨W1,⊥⟩=> iEff_car Ψ (#EFF_FREE, #l)%V (λ r : val, |=⟨⊥,W2⟩=> Φ r)) -∗
      EWP Free #l @ W1, W2 <| Ψ |> {{ Φ }}.
  Proof.
    iIntros "H". ewp_lam. ewp_pures.
    by iApply ewp_do_wupd.
  Qed.

  Lemma ewp_load l W1 W2 Ψ Φ :
    ▷ (|=⟨W1,⊥⟩=> iEff_car Ψ (#EFF_LOAD, #l)%V (λ r : val, |=⟨⊥,W2⟩=> Φ r)) -∗
      EWP !#l @ W1, W2 <| Ψ |> {{ Φ }}.
  Proof.
    iIntros "H". ewp_lam. ewp_pures.
    by iApply ewp_do_wupd.
  Qed.

  Lemma ewp_store l w W1 W2 Ψ Φ :
    ▷ (|=⟨W1,⊥⟩=> iEff_car Ψ (#EFF_STORE, (#l, w))%V (λ r : val, |=⟨⊥,W2⟩=> Φ r)) -∗
      EWP #l <- w @ W1, W2 <| Ψ |> {{ Φ }}.
  Proof.
    iIntros "H". ewp_lam. ewp_pures.
    by iApply ewp_do_wupd.
  Qed.

  Lemma eff_alloc v W1 W2 Ψ `{!heapEC Ψ} Φ :
    (∀ (l : Z),  l ↦ v ∗ meta_token l ⊤ =⟨W1,W2⟩=∗ Φ #l) -∗
    (|=⟨W1,⊥⟩=> iEff_car Ψ (#EFF_ALLOC, v)%V (λ r : val, |=⟨⊥,W2⟩=> Φ r)).
  Proof.
    iIntros "HΦ".
    iApply wupd_world_intro; first world_solver. iIntros "HC".
    iApply (hasEff_le ALLOC).
    iApply ALLOC_eq.
    iExists v. iSplit; first done.
    by iMod "HC".
  Qed.

  Lemma eff_free l v W1 W2 Ψ `{!dropHeapEC Ψ} Φ :
    l ↦ v -∗ (|=⟨W1,W2⟩=> Φ #()) -∗
    (|=⟨W1,⊥⟩=> iEff_car Ψ (#EFF_FREE, #l)%V (λ r : val, |=⟨⊥,W2⟩=> Φ r)).
  Proof.
    iIntros "H HΦ".
    iApply wupd_world_intro; first world_solver. iIntros "HC".
    iApply (hasEff_le FREE).
    iApply FREE_eq.
    iFrame. iSplit; first done.
    by iMod "HC".
  Qed.

  Lemma eff_load l q v W1 W2 Ψ `{!heapEC Ψ} Φ :
    l ↦{q} v -∗ (l ↦{q} v =⟨W1,W2⟩=∗ Φ v) -∗
    (|=⟨W1,⊥⟩=> iEff_car Ψ (#EFF_LOAD, #l)%V (λ r : val, |=⟨⊥,W2⟩=> Φ r)).
  Proof.
    iIntros "H HΦ".
    iApply wupd_world_intro; first world_solver. iIntros "HC".
    iApply (hasEff_le LOAD).
    iApply LOAD_eq.
    iFrame. iSplit; first done.
    by iMod "HC".
  Qed.

  Lemma eff_store l v w W1 W2 Ψ `{!heapEC Ψ} Φ :
    l ↦ v -∗ (l ↦ w =⟨W1,W2⟩=∗ Φ #()) -∗
    (|=⟨W1,⊥⟩=> iEff_car Ψ (#EFF_STORE, (#l, w))%V (λ r : val, |=⟨⊥,W2⟩=> Φ r)).
  Proof.
    iIntros "H HΦ".
    iApply wupd_world_intro; first world_solver. iIntros "HC".
    iApply (hasEff_le STORE).
    iApply STORE_eq.
    iFrame. iExists w. iSplit; first done.
    by iMod "HC".
  Qed.

  Lemma eff_alloc' v Ψ `{!heapEC Ψ} Φ :
    (∀ (l : Z),  l ↦ v ∗ meta_token l ⊤ -∗  Φ #l) -∗ iEff_car Ψ (#EFF_ALLOC, v)%V Φ.
  Proof.
    iIntros "HΦ".
    iApply (hasEff_le ALLOC).
    iApply ALLOC_eq.
    iFrame. auto.
  Qed.

  Lemma eff_free' l v Ψ `{!dropHeapEC Ψ} Φ :
    l ↦ v -∗ Φ #() -∗ iEff_car Ψ (#EFF_FREE, #l)%V Φ.
  Proof.
    iIntros "H HΦ".
    iApply (hasEff_le FREE).
    iApply FREE_eq.
    iFrame. auto.
  Qed.

  Lemma eff_load' l q v Ψ `{!heapEC Ψ} Φ :
    l ↦{q} v -∗ (l ↦{q} v -∗ Φ v) -∗ iEff_car Ψ (#EFF_LOAD, #l)%V Φ.
  Proof.
    iIntros "H HΦ".
    iApply (hasEff_le LOAD).
    iApply LOAD_eq.
    iFrame. auto.
  Qed.

  Lemma eff_store' l v w Ψ `{!heapEC Ψ} Φ :
    l ↦ v -∗ (l ↦ w -∗ Φ #()) -∗ iEff_car Ψ (#EFF_STORE, (#l, w))%V Φ.
  Proof.
    iIntros "H HΦ".
    iApply (hasEff_le STORE).
    iApply STORE_eq.
    iFrame. auto.
  Qed.
End client_rules.

Section proofmode.
  Context `{!heapGS Σ,!heapES Σ}.
  Implicit Types Φ : val → iProp Σ.
  Implicit Types Ψ : iEff Σ.
  Implicit Types Δ : envs (uPredI (iResUR Σ)).
  Implicit Types v : val.
  Context `{!heapEC Ψ}.

  Lemma tac_ewp_alloc Δ Δ' W1 W2 i K `{!NeutralEctx K} v Φ :
    MaybeIntoLaterNEnvs 1 Δ Δ' →
    (∀ l,
      match envs_app false (Esnoc Enil i (l ↦ v)) Δ' with
      | Some Δ'' =>
        envs_entails Δ'' (EWP fill K (Val $ LitV l) @ W1, W2 <|Ψ|> {{ Φ }})
      | None => False
      end) →
    envs_entails Δ (EWP fill K (Alloc (Val v)) @ W1, W2 <|Ψ|> {{ Φ }}).
  Proof.
    rewrite envs_entails_unseal=> ? HΔ.
    rewrite -ewp_bind; last done. eapply (bi.wand_apply (True) (▷_)). {
      apply bi.wand_entails.
      iIntros "H1 H2".
      iApply ewp_alloc. iNext. iApply eff_alloc.
      iIntros (l) "[Hl _]". iRevert (l) "Hl".
      iApply "H2".
    }
    rewrite left_id into_laterN_env_sound; apply bi.later_mono, bi.forall_intro=> l.
    specialize (HΔ l).
    destruct (envs_app _ _ _) as [Δ''|] eqn:HΔ'; [ | contradiction ].
    rewrite envs_app_sound //; simpl.
    apply bi.wand_intro_l. rewrite right_id bi.wand_elim_r.
    by iIntros "H !>"; iStopProof.
  Qed.

  Lemma tac_ewp_load Δ Δ' W1 W2 i K `{!NeutralEctx K} b l q v Φ :
    MaybeIntoLaterNEnvs 1 Δ Δ' →
    envs_lookup i Δ' = Some (b, l ↦{q} v)%I →
    envs_entails Δ' (EWP fill K (Val v) @ W1, W2 <|Ψ|> {{ Φ }}) →
    envs_entails Δ (EWP fill K (!#l) @ W1, W2 <|Ψ|> {{ Φ }}).
  Proof.
    rewrite envs_entails_unseal=> ?? Hi.
    rewrite -ewp_bind; last done. eapply (bi.wand_apply (▷_) (▷_)). {
      apply bi.wand_entails.
      iIntros "H1 H2".
      iApply ewp_load. iNext. iApply (eff_load with "H1"). iApply "H2".
    }
    rewrite into_laterN_env_sound -bi.later_sep envs_lookup_split //; simpl.
    apply bi.later_mono.
    destruct b; simpl.
    - iIntros "[#$ He]". iIntros "_". iApply Hi. iApply "He". by iFrame "#".
    - by apply bi.sep_mono_r, bi.wand_mono; last rewrite -wupd_intro.
  Qed.

  Lemma tac_ewp_store Δ Δ' W1 W2 i K `{!NeutralEctx K} l v v' Φ :
    MaybeIntoLaterNEnvs 1 Δ Δ' →
    envs_lookup i Δ' = Some (false, l ↦ v)%I →
    match envs_simple_replace i false (Esnoc Enil i (l ↦ v')) Δ' with
    | Some Δ'' => envs_entails Δ'' (EWP fill K (Val $ LitV LitUnit) @ W1, W2 <|Ψ|> {{ Φ }})
    | None => False
    end →
    envs_entails Δ (EWP fill K (#l <- (Val v')) @ W1, W2 <|Ψ|> {{ Φ }}).
  Proof.
    rewrite envs_entails_unseal=> ???.
    destruct (envs_simple_replace _ _ _) as [Δ''|] eqn:HΔ''; [ | contradiction ].
    rewrite -ewp_bind; last done. eapply (bi.wand_apply (▷_) (▷_)). {
      apply bi.wand_entails.
      iIntros "H1 H2".
      iApply ewp_store. iNext. iApply (eff_store with "H1"). iApply "H2".
    }
    rewrite into_laterN_env_sound -bi.later_sep envs_simple_replace_sound //; simpl.
    rewrite right_id. apply bi.later_mono, bi.sep_mono_r, bi.wand_mono; first done.
    by iIntros "H !>"; iStopProof.
  Qed.
End proofmode.

Lemma tac_ewp_free `{!heapGS Σ,!heapES Σ, !dropHeapEC Ψ} Δ Δ' W1 W2 i K `{!NeutralEctx K} l v Φ :
  MaybeIntoLaterNEnvs 1 Δ Δ' →
  envs_lookup i Δ' = Some (false, l ↦ v)%I →
  (let Δ'' := envs_delete false i false Δ' in
  envs_entails Δ'' (EWP fill K (Val $ LitV LitUnit) @ W1, W2 <|Ψ|> {{ Φ }})) →
  envs_entails Δ (EWP fill K (Free (LitV l)) @ W1, W2 <|Ψ|> {{ Φ }}).
Proof.
  rewrite envs_entails_unseal=> ? Hlk Hfin.
  rewrite -ewp_bind; last done. eapply (bi.wand_apply (▷ _) (▷ _)). {
    apply bi.wand_entails.
    iIntros "H1 H2".
    iApply ewp_free. iNext. iApply (eff_free with "H1"). iApply "H2".
  }
  rewrite into_laterN_env_sound -bi.later_sep envs_lookup_split //; simpl.
  etrans; last first.
  { apply bi.later_mono, bi.sep_mono_r. iIntros "H". iModIntro. iExact "H". }
  rewrite -Hfin (envs_lookup_sound' _ _ _ _ _ Hlk) bi.wand_elim_r.
  apply bi.later_mono, bi.sep_mono_r. done.
Qed.

Tactic Notation "ewp_alloc" ident(l) "as" constr(H) :=
  let Htmp := iFresh in
  let finish _ :=
    first [intros l | fail 1 "ewp_alloc:" l "not fresh"];
    lazymatch goal with
    | |- False => fail 1 "ewp_alloc:" H "not fresh"
    | _ => simpl; iDestructHyp Htmp as H
    end in
  ewp_pures;
  lazymatch goal with
  | |- envs_entails _ (ewp_def ?W1 ?W2 ?e ?Ψ ?ϕ) =>
    first
      [reshape_expr_greatest e ltac:(fun K e' =>
        eapply (tac_ewp_alloc _ _ _ _ Htmp K))
      |fail 1 "ewp_alloc: cannot find 'Alloc' in" e];
      [tc_solve
      |finish (); try ewp_value]
  | _ => fail "ewp_alloc: not an 'ewp'"
  end.

Tactic Notation "ewp_free" :=
  let solve_pointsto _ :=
    let l := match goal with |- _ = Some (_, (?l ↦{_} _)%I) => l end in
    iAssumptionCore || fail "ewp_free: cannot find " l " ↦ _" in
  ewp_pures;
  lazymatch goal with
  | |- envs_entails _ (ewp_def ?W1 ?W2 ?e ?Ψ ?ϕ) =>
    first
      [reshape_expr_greatest e ltac:(fun K e' =>
        eapply (tac_ewp_free _ _ _ _ _ K))
      |fail 1 "ewp_free: cannot find 'Free' in" e];
      [tc_solve
      |solve_pointsto ()
      |simpl; try ewp_value]
  | _ => fail "ewp_free: not an 'ewp'"
  end.

Tactic Notation "ewp_load" :=
  let solve_pointsto _ :=
    let l := match goal with |- _ = Some (_, (?l ↦{_} _)%I) => l end in
    iAssumptionCore || fail "ewp_load: cannot find " l " ↦ _" in
  ewp_pures;
  lazymatch goal with
  | |- envs_entails _ (ewp_def ?W1 ?W2 ?e ?Ψ ?ϕ) =>
    first
      [reshape_expr_greatest e ltac:(fun K e' =>
        eapply (tac_ewp_load _ _ _ _ _ K))
      |fail 1 "ewp_load: cannot find 'Load' in" e];
      [tc_solve
      |solve_pointsto ()
      |simpl; try ewp_value]
  | _ => fail "ewp_load: not an 'ewp'"
  end.

Tactic Notation "ewp_store" :=
  let solve_pointsto _ :=
    let l := match goal with |- _ = Some (_, (?l ↦ _)%I) => l end in
    iAssumptionCore || fail "ewp_store: cannot find " l " ↦ _" in
  ewp_pures;
  lazymatch goal with
  | |- envs_entails _ (ewp_def ?W1 ?W2 ?e ?Ψ ?ϕ) =>
    first
      [reshape_expr_greatest e ltac:(fun K e' =>
        eapply (tac_ewp_store _ _ _ _ _ K))
      |fail 1 "ewp_store: cannot find 'Store' in" e];
      [tc_solve
      |solve_pointsto ()
      |simpl; try ewp_value]
  | _ => fail "ewp_store: not an 'ewp'"
  end.

Global Hint Constructors heapEC: typeclass_instances.
Global Hint Cut [ ( _* ) Build_heapEC ( _* ) Build_heapEC  ] : typeclass_instances.
Global Hint Constructors dropHeapEC: typeclass_instances.
Global Hint Cut [ ( _* ) Build_dropHeapEC ( _* ) Build_dropHeapEC  ] : typeclass_instances.
Global Hint Cut [ ( _* ) dropHeapEC_heap ( _* ) Build_dropHeapEC  ] : typeclass_instances.
