(* This file is originally part of Iris (heap_lang/lib/spin_lock.v), and it
   has been modified for Ficus.

   Copyright: Iris developers and contributors
   Copyright (C) 2025-2026 Zichen Zhang, Simon Oddershede Gregersen,
   and Joseph Tassarotti
   SPDX-License-Identifier: BSD-3-Clause OR LGPL-3.0-or-later *)

From iris.proofmode Require Import proofmode.
From iris.base_logic Require Import token.
From pureficus.program_logic Require Import reasoning_rules.
From pureficus.language.effects Require Export atomheap.
From pureficus.language.worlds Require Export invariants.

(* must be imported after atomheap to override [lock] identifier *)
From pureficus.language Require Export lock.

Local Definition newlock : val := λ: <>, ref #false.
Local Definition try_acquire : val := λ: "l", CAS "l" #false #true.
Local Definition acquire : val :=
  rec: "acquire" "l" := if: try_acquire "l" then #() else "acquire" "l".
Local Definition release : val := λ: "l", "l" <- #false.

(** The CMRA we need. *)
Class spin_lockG Σ := LockG {
  #[local] lock_tokG :: tokenG Σ;
}.

Class spin_lockEC Σ `{!heapGS Σ, !heapES Σ, !invES Σ, !spin_lockG Σ} Ψ := LockEC {
  #[local] lock_cas :: casHeapEC Ψ;
}.

Definition spin_lockΣ : gFunctors := #[tokenΣ].

Global Instance subG_spin_lockΣ {Σ} : subG spin_lockΣ Σ → spin_lockG Σ.
Proof. solve_inG. Qed.

Section proof.
  Context `{!heapGS Σ, !heapES Σ, !invES Σ, !spin_lockG Σ}.
  Implicit Types (W : iWorld Σ) (Ψ : iEff Σ).
  Context `{!spin_lockEC Σ Ψ}.
  Let N := nroot .@ "spin_lock".

  Local Definition lock_inv (γ : gname) (l : Z) (R : iProp Σ) : iProp Σ :=
    ∃ b : bool, l ↦ #b ∗ if b then True else token γ ∗ R.

  Local Definition is_lock (γ : gname) (lk : val) (R : iProp Σ) : iProp Σ :=
    ∃ l: Z, ⌜lk = #l⌝ ∧ inv N (lock_inv γ l R).

  Local Definition locked (γ : gname) : iProp Σ := token γ.

  Local Lemma locked_exclusive (γ : gname) : locked γ -∗ locked γ -∗ False.
  Proof. iIntros "H1 H2". by iCombine "H1 H2" gives %?. Qed.

  (** The main proofs. *)
  Local Lemma is_lock_iff γ lk R1 R2 :
    is_lock γ lk R1 -∗ ▷ □ (R1 ∗-∗ R2) -∗ is_lock γ lk R2.
  Proof.
    iDestruct 1 as (l ->) "#Hinv"; iIntros "#HR".
    iExists l; iSplit; [done|]. iApply (inv_iff with "Hinv").
    iIntros "!> !>"; iSplit; iDestruct 1 as (b) "[Hl H]";
      iExists b; iFrame "Hl"; destruct b;
      first [done|iDestruct "H" as "[$ ?]"; by iApply "HR"].
  Qed.

  Local Lemma newlock_spec (R : iProp Σ) Φ :
    ▷ R -∗ ▷(∀ lk γ, is_lock γ lk R -∗ Φ lk) -∗ EWP newlock #() @ InvEn ⊤ <| ATOM (InvEn ⊤) Ψ |> {{ Φ }}.
  Proof.
    iIntros "HR HΦ".
    ewp_lam.
    ewp_apply ewp_alloc.
    iApply lft_ATOM.
    iApply (eff_alloc). iIntros (l) "[Hl _]".
    iMod token_alloc as (γ) "Hγ".
    iMod (inv_alloc ⊤ N (lock_inv γ l R) with "[-HΦ]") as "#Hinv".
    { iNext. iExists false. iFrame. }
    iModIntro. iApply "HΦ". iExists l. eauto.
  Qed.

  Local Lemma try_acquire_spec γ lk R Φ :
    ▷ is_lock γ lk R -∗ ▷ (∀ b, (if b is true then locked γ ∗ R else True) -∗ Φ #b) -∗
    EWP try_acquire lk @ InvEn ⊤ <| ATOM (InvEn ⊤) Ψ |> {{ Φ }}.
  Proof.
    iIntros "#Hl HΦ".
    ewp_lam. iDestruct "Hl" as (l ->) "#Hinv".
    iInv N as (b) "[>Hl HR]" "Hclose".
    ewp_apply ewp_cmpxchg with (InvEn ⊤).
    iApply lft_ATOM.
    destruct b.
    - iApply (eff_cmpxchg_fail with "Hl"); first done.
      iIntros "Hl".
      iMod ("Hclose" with "[$]") as "_".
      iModIntro. ewp_pures. by iApply "HΦ".
    - iApply (eff_cmpxchg_suc with "Hl"); first done.
      iIntros "Hl".
      iMod ("Hclose" with "[$]") as "_".
      iModIntro. ewp_pures. by iApply "HΦ".
  Qed.

  Local Lemma acquire_spec γ lk R Φ:
    ▷ is_lock γ lk R -∗ ▷ (locked γ ∗ R -∗ Φ #()) -∗ EWP acquire lk @ InvEn ⊤ <| ATOM (InvEn ⊤) Ψ |> {{ Φ }}.
  Proof.
    iIntros "#Hl HΦ". iLöb as "IH" forall (Φ).
    ewp_rec.
    ewp_apply (try_acquire_spec with "Hl") as (b) "Hif".
    destruct b; ewp_pures.
    - by iApply "HΦ".
    - by iApply "IH".
  Qed.

  Local Lemma release_spec γ lk R Φ:
    ▷ (is_lock γ lk R ∗ locked γ ∗ R) -∗ ▷ (Φ #()) -∗ EWP release lk @ InvEn ⊤ <| ATOM (InvEn ⊤) Ψ |> {{ Φ }}.
  Proof.
    iIntros "(#Hlock & Hlocked & HR) HΦ".
    ewp_lam.
    iDestruct "Hlock" as (l ->) "#Hlock".
    iInv N as (b) "[Hl _]" "Hclose".
    ewp_apply ewp_store. iApply lft_ATOM.
    iApply (eff_store with "Hl"). iIntros "Hl".
    iMod ("Hclose" with "[$]") as "_".
    iApply "HΦ".
  Qed.
End proof.

(* NOT an instance because users should choose explicitly to use it
     (using [Existing Instance]). *)
Definition spin_lock: lock :=
  {| lock.lockG := spin_lockG;
     lock.lockEC := spin_lockEC;
     lock.locked_exclusive _ _ _ _ _ := locked_exclusive;
     lock.is_lock_iff _ _ _ _ _  := is_lock_iff;
     lock.newlock_spec _ _ _ _ _ _ _ := newlock_spec;
     lock.acquire_spec _ _ _ _ _ _ _ := acquire_spec;
     lock.release_spec _ _ _ _ _ _ _ := release_spec |}.
