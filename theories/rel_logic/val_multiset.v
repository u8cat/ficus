(* This file is part of Ficus.

   Copyright (C) 2025-2026 Zichen Zhang, Simon Oddershede Gregersen,
   and Joseph Tassarotti
   SPDX-License-Identifier: BSD-3-Clause OR LGPL-3.0-or-later *)

From stdpp Require Import gmultiset.
From iris.proofmode Require Import proofmode.
From iris.algebra Require Import auth excl gmultiset.
From iris.base_logic.lib Require Export own.
From iris.program_logic Require Import language.
From ficus.language Require Export peff_lang.

Class val_multisetGS Σ := Val_multisetGS {
  val_multisetGS_inG :: inG Σ (authUR (gmultisetO val));
}.

Definition val_multisetΣ : gFunctors := #[GFunctor (authUR (gmultisetO val))].

#[global] Instance subG_val_multisetGS {Σ} : subG val_multisetΣ Σ → val_multisetGS Σ.
Proof. solve_inG. Qed.

Section resources.
  Context `{!val_multisetGS Σ}.

  Definition val_multiset_auth γ (vs : gmultiset val) :=
    own γ (● vs).
  Definition val_multiset_frag γ (v : val) : iProp Σ :=
    own γ (◯ {[+ v +]}).

End resources.

Section theory.
  Context `{!val_multisetGS Σ}.

  Lemma val_multiset_elem_of vs v γ :
    val_multiset_auth γ vs -∗ val_multiset_frag γ v -∗ ⌜v ∈ vs⌝.
  Proof.
    iIntros "Ha Hf".
    iDestruct (own_valid_2 with "Ha Hf")
      as %[?%gmultiset_included ?]%auth_both_valid_discrete.
    iPureIntro.
    multiset_solver.
  Qed.

  Lemma val_multiset_update vs v v' γ :
    val_multiset_auth γ vs -∗ val_multiset_frag γ v ==∗
    val_multiset_auth γ ({[+ v' +]} ⊎ (vs ∖ {[+ v +]})) ∗ val_multiset_frag γ v'.
  Proof.
    iIntros "Ha Hf".
    iDestruct (val_multiset_elem_of with "Ha Hf") as %?.
    iMod (own_update_2 with "Ha Hf") as "[$ $]"; [|done].
    eapply auth_update, gmultiset_local_update.
    rewrite (gmultiset_disj_union_difference' v vs) //.
    multiset_solver.
  Qed.

  Lemma val_multiset_update_alloc v vs γ :
    val_multiset_auth γ vs ==∗
    val_multiset_auth γ ({[+ v +]} ⊎ vs) ∗ val_multiset_frag γ v.
  Proof.
    iIntros "Ha".
    iMod (own_update with "Ha") as "[$ $]"; [|done].
    apply auth_update_alloc, gmultiset_local_update.
    multiset_solver.
  Qed.

  Lemma val_multiset_update_dealloc v vs γ :
    val_multiset_auth γ vs ∗ val_multiset_frag γ v ==∗
    val_multiset_auth γ (vs ∖ {[+ v +]}).
  Proof.
    iIntros "[Ha Hf]".
    iDestruct (val_multiset_elem_of with "Ha Hf") as %?.
    iMod (own_update_2 with "Ha Hf") as "$"; [|done].
    apply auth_update_dealloc, gmultiset_local_update.
    multiset_solver.
  Qed.

End theory.

Lemma val_multiset_init vs `{!val_multisetGS Σ} :
  ⊢ |==> ∃ γ, val_multiset_auth γ vs.
Proof.
  iMod (own_alloc (● vs)) as (γ) "$"; [|done].
  by apply auth_auth_valid.
Qed.
