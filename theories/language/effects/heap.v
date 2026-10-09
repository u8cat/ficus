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
From ficus.program_logic Require Import reasoning_rules transformer.
From ficus.language.effects Require Import state.

Definition EFF_ALLOCN:  Z := 0x89235913.
Definition EFF_FREE:    Z := 0x772376d0.
Definition EFF_LOAD:    Z := 0xf5d84a26.
Definition EFF_STORE:   Z := 0xdc51be8a.

(* ========================================================================== *)
(** * Implementation. *)

Definition AllocN: val := λ: "n" "init", do: (#EFF_ALLOCN, ("n","init")).
Definition Free: val := λ: "l", do: (#EFF_FREE, "l").
Definition Load: val := λ: "l", do: (#EFF_LOAD, "l").
Definition Store: val := λ: "l" "v", do: (#EFF_STORE, ("l","v")).
Notation Alloc := (AllocN (Val (LitV (LitInt 1)))) (only parsing).

(* -------------------------------------------------------------------------- *)
(** Notations. *)
Notation "! e" := (Load e%E) (at level 9, right associativity, format "! e") : expr_scope.
Notation "'ref' e" := (Alloc e%E) (at level 10) : expr_scope.
(* The unicode ← is already part of the notation "_ ← _; _" for bind. *)
Notation "e1 <- e2" := (Store e1%E e2%E) (at level 80) : expr_scope.

(* ========================================================================== *)
(** * Protocol. *)

(* TODO: get rid of [option] *)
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
Context `{!heapES Σ}.

Definition ALLOCN_META: iEff Σ :=
  >> (n: Z) x >> S! (PairV #EFF_ALLOCN (#n,x)) {{ ⌜(0<n)%Z⌝ }};
  << (l: Z) << R?(#l) {{ [∗ list] i ∈ seq 0 (Z.to_nat n), (l+Z.of_nat i)%Z ↦ x ∗ meta_token (l+Z.of_nat i)%Z ⊤ }}.

Definition ALLOC_META: iEff Σ :=
  >> x >> S! (PairV #EFF_ALLOCN (#1,x)) {{ True }};
  << (l: Z) << R?(#l) {{ l ↦ x ∗ meta_token l ⊤ }}.

Definition ALLOCN: iEff Σ :=
  >> (n: Z) x >> S! (PairV #EFF_ALLOCN (#n,x)) {{ ⌜(0<n)%Z⌝ }};
  << (l: Z) << R?(#l) {{ [∗ list] i ∈ seq 0 (Z.to_nat n), (l+Z.of_nat i)%Z ↦ x }}.

Definition ALLOC: iEff Σ :=
  >> x >> S! (PairV #EFF_ALLOCN (#1,x)) {{ True }};
  << (l: Z) << R?(#l) {{ l ↦ x }}.

Definition FREE: iEff Σ :=
  >> (l: Z) x >> S! (PairV #EFF_FREE #l) {{ l ↦ x }}; R?(#()) {{ True }}.

Definition LOAD: iEff Σ :=
  >> (l: Z) q x >> S! (PairV #EFF_LOAD #l) {{ l ↦{q} x }}; R?(x) {{ l ↦{q} x }}.

Definition STORE: iEff Σ :=
  >> (l: Z) x y >> S! (PairV #EFF_STORE (PairV #l y)) {{ l ↦ x }}; R?(#()) {{ l ↦ y }}.

Definition HEAP: iEff Σ := ALLOC <+> LOAD <+> STORE.
Definition DROP_HEAP : iEff Σ := HEAP <+> FREE.
Definition ARRAY_HEAP: iEff Σ := ALLOCN <+> LOAD <+> STORE.
Definition DROP_ARRAY_HEAP : iEff Σ := ARRAY_HEAP <+> FREE.
Definition HEAP_META: iEff Σ := ALLOC_META <+> LOAD <+> STORE.
Definition DROP_HEAP_META : iEff Σ := HEAP_META <+> FREE.
Definition ARRAY_HEAP_META: iEff Σ := ALLOCN_META <+> LOAD <+> STORE.
(* This is the heap of Iris HeapLang (without atomic operations) *)
Definition DROP_ARRAY_HEAP_META : iEff Σ := ARRAY_HEAP_META <+> FREE.
Definition IRIS_HEAP := DROP_ARRAY_HEAP_META.

Lemma ALLOCN_META_eq v Φ: iEff_car ALLOCN_META v Φ ⊣⊢
  (∃ (n: Z) x, ⌜ v = PairV #EFF_ALLOCN (#n,x) ⌝ ∗ ⌜(0<n)%Z⌝ ∗ (∀ l, ([∗ list] i ∈ seq 0 (Z.to_nat n), (l+Z.of_nat i)%Z ↦ x ∗ meta_token (l+Z.of_nat i)%Z ⊤) -∗ Φ #l)).
Proof. by rewrite /ALLOCN_META (iEff_tele_eq' [tele _ _] [tele _]). Qed.

Lemma ALLOC_META_eq v Φ: iEff_car ALLOC_META v Φ ⊣⊢
  (∃ x, ⌜ v = PairV #EFF_ALLOCN (#1,x) ⌝ ∗ True ∗ (∀ l, (l ↦ x ∗ meta_token l ⊤) -∗ Φ #l)).
Proof. by rewrite /ALLOC_META (iEff_tele_eq' [tele _] [tele _]). Qed.

Lemma ALLOCN_eq v Φ: iEff_car ALLOCN v Φ ⊣⊢
  (∃ (n: Z) x, ⌜ v = PairV #EFF_ALLOCN (#n,x) ⌝ ∗ ⌜(0<n)%Z⌝ ∗ (∀ l, ([∗ list] i ∈ seq 0 (Z.to_nat n), (l+Z.of_nat i)%Z ↦ x) -∗ Φ #l)).
Proof. by rewrite /ALLOCN_META (iEff_tele_eq' [tele _ _] [tele _]). Qed.

Lemma ALLOC_eq v Φ: iEff_car ALLOC v Φ ⊣⊢
  (∃ x, ⌜ v = PairV #EFF_ALLOCN (#1,x) ⌝ ∗ True ∗ (∀ l, l ↦ x -∗ Φ #l)).
Proof. by rewrite /ALLOC_META (iEff_tele_eq' [tele _] [tele _]). Qed.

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

Global Instance tagged_allocn_meta: tagged_iEff ALLOCN_META {[EFF_ALLOCN]}.
Proof.
  constructor.
  iIntros (v Φ) "H".
  rewrite ALLOCN_META_eq.
  iDestruct "H" as (??) "[-> _]".
  by iExists _, _.
Qed.

Global Instance tagged_alloc_meta: tagged_iEff ALLOC_META {[EFF_ALLOCN]}.
Proof.
  constructor.
  iIntros (v Φ) "H".
  rewrite ALLOC_META_eq.
  iDestruct "H" as (?) "[-> _]".
  by iExists _, _.
Qed.

Global Instance tagged_allocn: tagged_iEff ALLOCN {[EFF_ALLOCN]}.
Proof.
  constructor.
  iIntros (v Φ) "H".
  rewrite ALLOCN_eq.
  iDestruct "H" as (??) "[-> _]".
  by iExists _, _.
Qed.

Global Instance tagged_alloc: tagged_iEff ALLOC {[EFF_ALLOCN]}.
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

Lemma iEff_le_ALLOC_ALLOCN: ⊢ (ALLOC ⊑ ALLOCN)%ieff.
Proof.
  iIntros "!#" (v Φ).
  rewrite ALLOC_eq ALLOCN_eq.
  iDestruct 1 as (x -> _) "HΦ".
  iExists 1%Z, x. do 2 (iSplit; first done).
  iIntros (l) "Hl". iApply "HΦ".
  replace (Z.to_nat 1) with 1 by lia.
  by rewrite big_sepL_singleton right_id_L.
Qed.

Lemma iEff_le_ALLOC_ALLOC_META: ⊢ (ALLOC ⊑ ALLOC_META)%ieff.
Proof.
  iIntros "!#" (v Φ).
  rewrite ALLOC_eq ALLOC_META_eq.
  iDestruct 1 as (x -> _) "HΦ".
  iExists x. do 2 (iSplit; first done).
  iIntros (l) "[Hl _]". by iApply "HΦ".
Qed.

Lemma iEff_le_ALLOCN_ALLOCN_META: ⊢ (ALLOCN ⊑ ALLOCN_META)%ieff.
Proof.
  iIntros "!#" (v Φ).
  rewrite ALLOCN_eq ALLOCN_META_eq.
  iDestruct 1 as (x n -> ?) "HΦ".
  iExists x, n. do 2 (iSplit; first done).
  iIntros (l) "H". iApply "HΦ".
  iApply (big_sepL_mono with "H").
  iIntros (???) "[$ _]".
Qed.

Lemma iEff_le_ALLOC_META_ALLOCN_META: ⊢ (ALLOC_META ⊑ ALLOCN_META)%ieff.
Proof.
  iIntros "!#" (v Φ).
  rewrite ALLOC_META_eq ALLOCN_META_eq.
  iDestruct 1 as (x -> _) "HΦ".
  iExists 1%Z, x. do 2 (iSplit; first done).
  iIntros (l) "Hl". iApply "HΦ".
  replace (Z.to_nat 1) with 1 by lia.
  by rewrite big_sepL_singleton right_id_L.
Qed.

Global Instance: LowerProtocol ALLOCN ALLOC := iEff_le_ALLOC_ALLOCN.
Global Instance: LowerProtocol ALLOC_META ALLOC := iEff_le_ALLOC_ALLOC_META.
Global Instance: LowerProtocol ALLOCN_META ALLOCN | 0 := iEff_le_ALLOCN_ALLOCN_META.
Global Instance: LowerProtocol ALLOCN_META ALLOC_META | 1 := iEff_le_ALLOC_META_ALLOCN_META.

Global Instance allocn_atomic v w : EffectAtomic (AllocN (Val v) (Val w)) (#EFF_ALLOCN, (v,w)) 6.
Proof. solve_effect_atomic. Qed.
Global Instance free_atomic v : EffectAtomic (Free (Val v)) (#EFF_FREE, v) 3.
Proof. solve_effect_atomic. Qed.
Global Instance load_atomic v : EffectAtomic (Load (Val v)) (#EFF_LOAD, v) 3.
Proof. solve_effect_atomic. Qed.
Global Instance store_atomic v1 v2 : EffectAtomic (Store (Val v1) (Val v2)) (#EFF_STORE, (v1,v2)) 6.
Proof. solve_effect_atomic. Qed.

Global Instance alloc_atomic_prot v : EffectAtomicProt (Alloc (Val v)) ALLOC | 0 := {}.
Global Instance alloc_atomic_prot_meta v : EffectAtomicProt (Alloc (Val v)) ALLOC_META | 1 := {}.
Global Instance allocn_atomic_prot v w : EffectAtomicProt (AllocN (Val v) (Val w)) ALLOCN | 2 := {}.
Global Instance allocn_atomic_prot_meta v w : EffectAtomicProt (AllocN (Val v) (Val w)) ALLOCN_META | 3 := {}.
Global Instance free_atomic_prot v : EffectAtomicProt (Free (Val v)) FREE := {}.
Global Instance load_atomic_prot v : EffectAtomicProt (Load (Val v)) LOAD := {}.
Global Instance store_atomic_prot v1 v2 : EffectAtomicProt (Store (Val v1) (Val v2)) STORE := {}.
End protocol.

Section client_rules.
  Context `{!heapGS Σ, !stateE Σ, !heapES Σ}.
  Implicit Type Φ: val → iProp Σ.

  Lemma ewp_allocN_meta_seq (n : Z) v W1 W2 :
    (0 < n)%Z →
    {{{ True }}}
      AllocN #n v @ W1, W2 <| ALLOCN_META |>
    {{{ (l : Z), RET #l; [∗ list] i ∈ seq 0 (Z.to_nat n),
      (l+Z.of_nat i) ↦ v ∗ meta_token (l+Z.of_nat i)%Z ⊤ }}}.
  Proof.
    iIntros (H ???) "_ HΦ". ewp_lam. ewp_pures.
    iApply ewp_do_wupd.
    iApply wupd_world_intro; first world_solver. iIntros "HC".
    iApply (TCEffLe_le ALLOCN_META).
    iApply ALLOCN_META_eq.
    iFrame. iExists n, v. do 2 (iSplit; first done).
    by iMod "HC".
  Qed.

  Lemma ewp_alloc_meta v W1 W2 :
    {{{ True }}}
      Alloc v @ W1, W2 <| ALLOC_META |>
    {{{ (l : Z), RET #l; l ↦ v ∗ meta_token l ⊤ }}}.
  Proof.
    iIntros (???) "_ HΦ". ewp_lam. ewp_pures.
    iApply ewp_do_wupd.
    iApply wupd_world_intro; first world_solver. iIntros "HC".
    iApply (TCEffLe_le ALLOC_META).
    iApply ALLOC_META_eq.
    iFrame. iExists v. do 2 (iSplit; first done).
    by iMod "HC".
  Qed.

  Lemma ewp_allocN_seq (n : Z) v W1 W2 :
    (0 < n)%Z →
    {{{ True }}}
      AllocN #n v @ W1, W2 <| ALLOCN |>
    {{{ (l : Z), RET #l; [∗ list] i ∈ seq 0 (Z.to_nat n),
      (l+Z.of_nat i) ↦ v }}}.
  Proof.
    iIntros (H ???) "_ HΦ". ewp_lam. ewp_pures.
    iApply ewp_do_wupd.
    iApply wupd_world_intro; first world_solver. iIntros "HC".
    iApply (TCEffLe_le ALLOCN).
    iApply ALLOCN_eq.
    iFrame. iExists n, v. do 2 (iSplit; first done).
    by iMod "HC".
  Qed.

  Lemma ewp_alloc v W1 W2 :
    {{{ True }}}
      ref v @ W1, W2 <| ALLOC |>
    {{{ (l : Z), RET #l; l ↦ v }}}.
  Proof.
    iIntros (???) "_ HΦ". ewp_lam. ewp_pures.
    iApply ewp_do_wupd.
    iApply wupd_world_intro; first world_solver. iIntros "HC".
    iApply (TCEffLe_le ALLOC).
    iApply ALLOC_eq.
    iFrame. iExists v. do 2 (iSplit; first done).
    by iMod "HC".
  Qed.

  Lemma ewp_free l v W1 W2 :
    {{{ ▷ l ↦ v }}}
      Free #l @ W1, W2 <| FREE |>
    {{{ RET #(); True }}}.
  Proof.
    iIntros (???) "H HΦ". ewp_lam. ewp_pures.
    iApply ewp_do_wupd.
    iApply wupd_world_intro; first world_solver. iIntros "HC".
    iApply (TCEffLe_le FREE).
    iApply FREE_eq.
    iFrame. iSplit; first done.
    iMod "HC". iApply "HΦ". done.
  Qed.

  Lemma ewp_load l q v W1 W2 :
    {{{ ▷ l ↦{q} v }}}
      !#l @ W1, W2 <| LOAD |>
    {{{ RET v; l ↦{q} v }}}.
  Proof.
    iIntros (???) "H HΦ". ewp_lam. ewp_pures.
    iApply ewp_do_wupd.
    iApply wupd_world_intro; first world_solver. iIntros "HC".
    iApply (TCEffLe_le LOAD).
    iApply LOAD_eq.
    iFrame. iSplit; first done.
    by iMod "HC".
  Qed.

  Lemma ewp_store l v w W1 W2 :
    {{{ ▷ l ↦ v }}}
      #l <- w @ W1, W2 <| STORE |>
    {{{ RET #(); l ↦ w }}}.
  Proof.
    iIntros (???) "H HΦ". ewp_lam. ewp_pures.
    iApply ewp_do_wupd.
    iApply wupd_world_intro; first world_solver. iIntros "HC".
    iApply (TCEffLe_le STORE).
    iApply STORE_eq.
    iFrame. iExists w. iSplit; first done.
    by iMod "HC".
  Qed.
End client_rules.

Section proofmode.
  Context `{!heapGS Σ,!heapES Σ}.
  Implicit Types Φ : val → iProp Σ.
  Implicit Types Ψ : iEff Σ.
  Implicit Types Δ : envs (uPredI (iResUR Σ)).
  Implicit Types v : val.

  Lemma tac_ewp_alloc_meta Δ Δ' Ψ W1 `{!LiftProtocol Ψ ALLOC_META W_end Ψ' Post} W2 i K `{!NeutralEctx K} v Φ :
    MaybeIntoLaterNEnvs 1 Δ Δ' →
    (∀ l,
      match envs_app false (Esnoc Enil i (l ↦ v ∗ meta_token l ⊤)) Δ' with
      | Some Δ'' =>
        envs_entails Δ'' (|=⟨W1,(if W_end is Some W then W else W1)⟩=>Post (EWP fill K (Val $ LitV l) @ (if W_end is Some W then W else W1), W2 <|Ψ|> {{ Φ }})%I)
      | None => False
      end) →
    envs_entails Δ (EWP fill K (Alloc (Val v)) @ W1, W2 <|Ψ|> {{ Φ }}).
  Proof.
    pose proof (lift_protocol_le Ψ ALLOC_META).
    rewrite envs_entails_unseal=> ? HΔ.
    rewrite -(ewp_bind K (if W_end is Some W then W else W1)); last done. eapply (bi.wand_apply (_) (▷_)). {
      apply bi.wand_entails.
      iIntros "H1 H2".
      iApply lift_ewp.
      { by destruct W_end. }
      iApply (ewp_alloc_meta with "H1"). iApply "H2".
    }
    rewrite left_id into_laterN_env_sound; apply bi.later_mono, bi.forall_intro=> l.
    specialize (HΔ l).
    destruct (envs_app _ _ _) as [Δ''|] eqn:HΔ'; [ | contradiction ].
    rewrite envs_app_sound //; simpl.
    apply bi.wand_intro_l. rewrite right_id bi.wand_elim_r.
    by iIntros "H"; iStopProof.
  Qed.

  Lemma tac_ewp_alloc Δ Δ' Ψ W1 `{!LiftProtocol Ψ ALLOC W_end Ψ' Post} W2 i K `{!NeutralEctx K} v Φ :
    MaybeIntoLaterNEnvs 1 Δ Δ' →
    (∀ l,
      match envs_app false (Esnoc Enil i (l ↦ v)) Δ' with
      | Some Δ'' =>
        envs_entails Δ'' (|=⟨W1,(if W_end is Some W then W else W1)⟩=>Post (EWP fill K (Val $ LitV l) @ (if W_end is Some W then W else W1), W2 <|Ψ|> {{ Φ }})%I)
      | None => False
      end) →
    envs_entails Δ (EWP fill K (Alloc (Val v)) @ W1, W2 <|Ψ|> {{ Φ }}).
  Proof.
    pose proof (lift_protocol_le Ψ ALLOC).
    rewrite envs_entails_unseal=> ? HΔ.
    rewrite -(ewp_bind K (if W_end is Some W then W else W1)); last done. eapply (bi.wand_apply (_) (▷_)). {
      apply bi.wand_entails.
      iIntros "H1 H2".
      iApply lift_ewp.
      { by destruct W_end. }
      iApply (ewp_alloc with "H1"). iApply "H2".
    }
    rewrite left_id into_laterN_env_sound; apply bi.later_mono, bi.forall_intro=> l.
    specialize (HΔ l).
    destruct (envs_app _ _ _) as [Δ''|] eqn:HΔ'; [ | contradiction ].
    rewrite envs_app_sound //; simpl.
    apply bi.wand_intro_l. rewrite right_id bi.wand_elim_r.
    by iIntros "H"; iStopProof.
  Qed.

  Lemma tac_ewp_free Δ Δ' Ψ W1 `{!LiftProtocol Ψ FREE W_end Ψ' Post} W2 i K `{!NeutralEctx K} l v Φ :
    MaybeIntoLaterNEnvs 1 Δ Δ' →
    envs_lookup i Δ' = Some (false, l ↦ v)%I →
    (let Δ'' := envs_delete false i false Δ' in
    envs_entails Δ'' (|=⟨W1,(if W_end is Some W then W else W1)⟩=>Post (EWP fill K (Val $ LitV LitUnit) @ (if W_end is Some W then W else W1), W2 <|Ψ|> {{ Φ }})%I)) →
    envs_entails Δ (EWP fill K (Free (LitV l)) @ W1, W2 <|Ψ|> {{ Φ }}).
  Proof.
    pose proof (lift_protocol_le Ψ FREE).
    rewrite envs_entails_unseal=> ? Hlk Hfin.
    rewrite -(ewp_bind K (if W_end is Some W then W else W1)); last done. eapply (bi.wand_apply (▷ _) (▷ _)). {
      apply bi.wand_entails.
      iIntros "H1 H2".
      iApply lift_ewp.
      { by destruct W_end. }
      iApply (ewp_free with "H1"). iNext. iIntros "_". iApply "H2".
    }
    rewrite into_laterN_env_sound -bi.later_sep envs_lookup_split //; simpl.
    etrans; last first.
    { apply bi.later_mono, bi.sep_mono_r. iIntros "H". iExact "H". }
    rewrite -Hfin (envs_lookup_sound' _ _ _ _ _ Hlk) bi.wand_elim_r.
    apply bi.later_mono, bi.sep_mono_r. done.
  Qed.

  Lemma tac_ewp_load Δ Δ' Ψ W1 `{!LiftProtocol Ψ LOAD W_end Ψ' Post} W2 i K `{!NeutralEctx K} b l q v Φ :
    MaybeIntoLaterNEnvs 1 Δ Δ' →
    envs_lookup i Δ' = Some (b, l ↦{q} v)%I →
    envs_entails Δ' (|=⟨W1,(if W_end is Some W then W else W1)⟩=>Post (EWP fill K (Val v) @ (if W_end is Some W then W else W1), W2 <|Ψ|> {{ Φ }})%I) →
    envs_entails Δ (EWP fill K (!#l) @ W1, W2 <|Ψ|> {{ Φ }}).
  Proof.
    pose proof (lift_protocol_le Ψ LOAD).
    rewrite envs_entails_unseal=> ?? Hi.
    rewrite -(ewp_bind K (if W_end is Some W then W else W1)); last done. eapply (bi.wand_apply (▷_) (▷_)). {
      apply bi.wand_entails.
      iIntros "H1 H2".
      iApply lift_ewp.
      { by destruct W_end. }
      iApply (ewp_load with "H1"). iApply "H2".
    }
    rewrite into_laterN_env_sound -bi.later_sep envs_lookup_split //; simpl.
    apply bi.later_mono.
    destruct b; simpl.
    - iIntros "[#$ He]". iIntros "_". iApply Hi. iApply "He". by iFrame "#".
    - by apply bi.sep_mono_r, bi.wand_mono.
  Qed.

  Lemma tac_ewp_store Δ Δ' Ψ W1 `{!LiftProtocol Ψ STORE W_end Ψ' Post} W2 i K `{!NeutralEctx K} l v v' Φ :
    MaybeIntoLaterNEnvs 1 Δ Δ' →
    envs_lookup i Δ' = Some (false, l ↦ v)%I →
    match envs_simple_replace i false (Esnoc Enil i (l ↦ v')) Δ' with
    | Some Δ'' => envs_entails Δ'' (|=⟨W1,(if W_end is Some W then W else W1)⟩=>Post (EWP fill K (Val $ LitV LitUnit) @ (if W_end is Some W then W else W1), W2 <|Ψ|> {{ Φ }})%I)
    | None => False
    end →
    envs_entails Δ (EWP fill K (#l <- (Val v')) @ W1, W2 <|Ψ|> {{ Φ }}).
  Proof.
    pose proof (lift_protocol_le Ψ STORE).
    rewrite envs_entails_unseal=> ???.
    destruct (envs_simple_replace _ _ _) as [Δ''|] eqn:HΔ''; [ | contradiction ].
    rewrite -(ewp_bind K (if W_end is Some W then W else W1)); last done. eapply (bi.wand_apply (▷_) (▷_)). {
      apply bi.wand_entails.
      iIntros "H1 H2".
      iApply lift_ewp.
      { by destruct W_end. }
      iApply (ewp_store with "H1"). iApply "H2".
    }
    rewrite into_laterN_env_sound -bi.later_sep envs_simple_replace_sound //; simpl.
    rewrite right_id. apply bi.later_mono, bi.sep_mono_r, bi.wand_mono; first done.
    by iIntros "H"; iStopProof.
  Qed.
End proofmode.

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
        eapply (tac_ewp_alloc _ _ Ψ W1 W2 Htmp K))
      |fail 1 "ewp_alloc: cannot find 'Alloc' in" e];
      [tc_solve
      |finish (); try iModIntro; try ewp_value]
  | _ => fail "ewp_alloc: not an 'ewp'"
  end.

Tactic Notation "ewp_alloc" ident(l) "as" constr(H1) constr(H2) :=
  let Htmp := iFresh in
  let H := eval lazy in ("[" ++ H1 ++ " " ++ H2 ++ "]" )%string in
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
        eapply (tac_ewp_alloc_meta _ _ Ψ W1 W2 Htmp K))
      |fail 1 "ewp_alloc: cannot find 'Alloc' in" e];
      [tc_solve
      |finish (); try iModIntro; try ewp_value]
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
        eapply (tac_ewp_free _ _ Ψ W1 W2 _ K))
      |fail 1 "ewp_free: cannot find 'Free' in" e];
      [tc_solve
      |solve_pointsto ()
      |simpl; try iModIntro; try ewp_value]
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
        eapply (tac_ewp_load _ _ Ψ W1 W2 _ K))
      |fail 1 "ewp_load: cannot find 'Load' in" e];
      [tc_solve
      |solve_pointsto ()
      |simpl; try iModIntro; try ewp_value]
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
        eapply (tac_ewp_store _ _ Ψ W1 W2 _ K))
      |fail 1 "ewp_store: cannot find 'Store' in" e];
      [tc_solve
      |solve_pointsto ()
      |simpl; try iModIntro; try ewp_value]
  | _ => fail "ewp_store: not an 'ewp'"
  end.

Goal ∀ `{!heapGS Σ, !heapES Σ} W,
  ⊢ EWP (let: "l" := ref #1 in "l" <- !"l" + #2;;
         let: "v" := !"l" in Free "l";; ref #();; "v") @ W <|IRIS_HEAP|> {{ v, ⌜ v = #3 ⌝ }}.
Proof.
  intros Σ ?? W.
  ewp_alloc l as "Hl".
  ewp_pures.
  ewp_load.
  ewp_pures.
  ewp_store.
  ewp_pures.
  ewp_load.
  ewp_pures.
  ewp_free.
  ewp_pures.
  ewp_alloc l' as "Hl" "Hmeta".
  ewp_pures.
  done.
Qed.
