(* This file is originally part of Iris (heap_lang/lib/spin_lock.v), and it
   has been modified for Ficus.

   Copyright: Iris developers and contributors
   Copyright (C) 2025-2026 Zichen Zhang, Simon Oddershede Gregersen,
   and Joseph Tassarotti
   SPDX-License-Identifier: BSD-3-Clause OR LGPL-3.0-or-later *)

From iris.proofmode Require Import proofmode.
From iris.base_logic Require Import token.
From ficus.program_logic Require Import reasoning_rules.
From ficus.language.effects Require Export atomheap.
From ficus.language.worlds Require Export invariants.

(* must be imported after atomheap to override [lock] identifier *)
From ficus.language Require Export lock.

Local Definition newlock : val := λ: <>, ref #false.
Local Definition try_acquire : val := λ: "l", CAS "l" #false #true.
Local Definition acquire : val :=
  rec: "acquire" "l" := if: try_acquire "l" then #() else "acquire" "l".
Local Definition release : val := λ: "l", "l" <- #false.

(** The CMRA we need. *)
Class spin_lockG Σ := LockG {
  #[local] lock_tokG :: tokenG Σ;
}.

Definition SPIN_LOCK `{!heapGS Σ, !heapES Σ} := CAS_HEAP.

Definition spin_lockΣ : gFunctors := #[tokenΣ].

Global Instance subG_spin_lockΣ {Σ} : subG spin_lockΣ Σ → spin_lockG Σ.
Proof. solve_inG. Qed.

Section proof.
  Context `{!heapGS Σ, !heapES Σ, !invES Σ, !spin_lockG Σ}.
  Implicit Types (W : iWorld Σ) (Ψ : iEff Σ).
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

  Local Lemma newlock_spec (R : iProp Σ) :
    {{{ R }}} newlock #() @ InvEn ⊤ <| ATOM (InvEn ⊤) SPIN_LOCK |>
    {{{ lk γ, RET lk; is_lock γ lk R }}}.
  Proof.
    iIntros (Ψ Φ ?%activate) "HR HΦ".
    ewp_lam.
    ewp_alloc l as "Hl".
    iMod token_alloc as (γ) "Hγ".
    iMod (inv_alloc N (lock_inv γ l R) with "[-HΦ]") as "#Hinv".
    { iNext. iExists false. iFrame. }
    iModIntro. iApply "HΦ". iExists l. eauto.
  Qed.

  Local Lemma try_acquire_spec γ lk R Ψ Φ `{!TCEffLe (ATOM (InvEn ⊤) SPIN_LOCK) Ψ} :
    ▷ is_lock γ lk R -∗ ▷ (∀ b, (if b is true then locked γ ∗ R else True) -∗ Φ #b) -∗
    EWP try_acquire lk @ InvEn ⊤ <| Ψ |> {{ Φ }}.
  Proof.
    protocol_parameter Ψ.
    iIntros "#Hl HΦ".
    ewp_lam. iDestruct "Hl" as (l ->) "#Hinv".
    iInv N as (b) "[>Hl HR]" "Hclose".
    destruct b.
    - ewp_cmpxchg_fail.
      iMod ("Hclose" with "[$]") as "_".
      iModIntro. ewp_pures. by iApply "HΦ".
    - ewp_cmpxchg_suc.
      iMod ("Hclose" with "[$]") as "_".
      iModIntro. ewp_pures. by iApply "HΦ".
  Qed.

  Local Lemma acquire_spec γ lk R :
    {{{ is_lock γ lk R }}}
      acquire lk @ InvEn ⊤ <| ATOM (InvEn ⊤) SPIN_LOCK |>
    {{{ RET #(); locked γ ∗ R }}}.
  Proof.
    iIntros (Ψ Φ ?%activate) "#Hl HΦ". iLöb as "IH" forall (Φ).
    ewp_rec.
    ewp_apply (try_acquire_spec with "Hl") as (b) "Hif".
    destruct b; ewp_pures.
    - by iApply "HΦ".
    - by iApply "IH".
  Qed.

  Local Lemma release_spec γ lk R :
    {{{ is_lock γ lk R ∗ locked γ ∗ R }}}
      release lk @ InvEn ⊤ <| ATOM (InvEn ⊤) SPIN_LOCK |>
    {{{ RET #(); True }}}.
  Proof.
    iIntros (Ψ Φ ?%activate) "(#Hlock & Hlocked & HR) HΦ".
    ewp_lam.
    iDestruct "Hlock" as (l ->) "#Hlock".
    iInv N as (b) "[Hl _]" "Hclose".
    ewp_store.
    iMod ("Hclose" with "[$]") as "_".
    iApply "HΦ". auto.
  Qed.
End proof.

(* NOT an instance because users should choose explicitly to use it
     (using [Existing Instance]). *)
Definition spin_lock: lock :=
  {| lock.lockG := spin_lockG;
     lock.LOCK _ _ _ := SPIN_LOCK;
     lock.locked_exclusive _ _ _ _ _ := locked_exclusive;
     lock.is_lock_iff _ _ _ _ _  := is_lock_iff;
     lock.newlock_spec _ _ _ _ _ := newlock_spec;
     lock.acquire_spec _ _ _ _ _ := acquire_spec;
     lock.release_spec _ _ _ _ _ := release_spec |}.
