(* This file is originally part of Iris (heap_lang/lib/spawn.v), and it has
   been modified for Ficus.

   Copyright: Iris developers and contributors
   Copyright (C) 2025-2026 Zichen Zhang, Simon Oddershede Gregersen,
   and Joseph Tassarotti
   SPDX-License-Identifier: BSD-3-Clause OR LGPL-3.0-or-later *)

From iris.proofmode Require Import proofmode.
From iris.algebra Require Import excl.
From ficus.program_logic Require Import reasoning_rules.
From ficus.language.effects Require Export heap conc.
From ficus.language.worlds Require Export invariants.

Definition spawn : val :=
  λ: "f",
    let: "c" := ref NONE in
    Fork ("c" <- SOME ("f" #())) ;; "c".
Definition join : val :=
  rec: "join" "c" :=
    match: !"c" with
      SOME "x" => "x"
    | NONE => "join" "c"
    end.

(** The CMRA & functor we need. *)
(* Not bundling heapGS, as it may be shared with other users. *)
Class spawnG Σ := SpawnG { spawn_tokG : inG Σ (exclR unitO) }.
Local Existing Instance spawn_tokG.

Definition spawnΣ : gFunctors := #[GFunctor (exclR unitO)].

Global Instance subG_spawnΣ {Σ} : subG spawnΣ Σ → spawnG Σ.
Proof. solve_inG. Qed.

(** Now we come to the Iris part of the proof. *)
Section proof.
Context `{!heapGS Σ, !spawnG Σ, !heapES Σ, !invES Σ}.
Context (N : namespace).

Definition spawn_inv (γ : gname) (l : Z) (Q : val → iProp Σ) : iProp Σ :=
  ∃ lv, l ↦ lv ∗ (⌜lv = NONEV⌝ ∨
                  ∃ w, ⌜lv = SOMEV w⌝ ∗ (Q w ∨ own γ (Excl ()))).

Definition join_handle (l : Z) (Q : val → iProp Σ) : iProp Σ :=
  ∃ γ, own γ (Excl ()) ∗ inv N (spawn_inv γ l Q).

Global Instance spawn_inv_ne n γ l :
  Proper (pointwise_relation val (dist n) ==> dist n) (spawn_inv γ l).
Proof. solve_proper. Qed.
Global Instance join_handle_ne n l :
  Proper (pointwise_relation val (dist n) ==> dist n) (join_handle l).
Proof. solve_proper. Qed.

(** The main proofs. *)
Lemma spawn_spec (Q : val → iProp Σ) (f : val) Ψf Ψ Φ :
  TCAnd (TCEffLe (CONC (InvEn ⊤) Ψf) Ψ) (TCEffLe (ALLOC<+>STORE) Ψf) →
  ▷ (EWP f #() @ InvEn ⊤ <| CONC (InvEn ⊤) Ψf |> {{ r, Q r }}) -∗
  ▷ (∀ l, join_handle l Q -∗ Φ #l) -∗ EWP spawn f @ InvEn ⊤ <| Ψ |> {{ Φ }}.
Proof.
  intros [??].
  protocol_parameter Ψ. protocol_parameter Ψf.
  iIntros "Hf HΦ". ewp_lam.
  ewp_alloc l as "Hl".
  iMod (own_alloc (Excl ())) as (γ) "Hγ"; first done.
  iMod (inv_alloc N (spawn_inv γ l Q) with "[Hl]") as "#HInv".
  { iNext. iExists NONEV. iFrame; eauto. }
  ewp_pures.
  ewp_apply (ewp_fork with "[Hf]").
  - iNext. ewp_bind (f #()).
    iApply (ewp_wand with "Hf"). iIntros (v) "Hv".
    ewp_pures.
    iInv N as (v') "[Hl ?]" "Hclose".
    ewp_store.
    iMod ("Hclose" with "[-]") as "$".
    { iFrame "Hl". eauto with iFrame. }
    eauto.
  - ewp_pures. iApply "HΦ". iModIntro. unfold join_handle. eauto.
Qed.

Lemma join_spec (Q : val → iProp Σ) l Ψf Ψ Φ :
  TCAnd (TCEffLe (CONC (InvEn ⊤) Ψf) Ψ) (TCEffLe LOAD Ψf) →
  ▷ join_handle l Q -∗ ▷ (∀ v, Q v -∗ Φ v) -∗ EWP join #l @ InvEn ⊤ <| Ψ |> {{ Φ }}.
Proof.
  intros [??].
  protocol_parameter Ψ. protocol_parameter Ψf.
  iIntros "H HΦ". iDestruct "H" as (γ) "[Hγ #?]".
  iLöb as "IH". ewp_rec.
  iInv N as (v) "[Hl Hinv]" "Hclose".
  ewp_load.
  iDestruct "Hinv" as "[->|Hinv]".
  - iMod ("Hclose" with "[$Hl]"); first eauto.
    iModIntro.
    ewp_pures. iApply ("IH" with "Hγ [HΦ]"). auto.
  - iDestruct "Hinv" as (v' ->) "[HΨ|Hγ']".
    + iMod ("Hclose" with "[$Hl Hγ]"); first eauto with iFrame.
      iModIntro. ewp_pures. by iApply "HΦ".
    + iCombine "Hγ Hγ'" gives %[].
Qed.
End proof.

Global Typeclasses Opaque join_handle.
