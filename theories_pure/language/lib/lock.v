(* This file is originally part of Iris (heap_lang/lib/lock.v), and it has
   been modified for Ficus.

   Copyright: Iris developers and contributors
   Copyright (C) 2025-2026 Zichen Zhang, Simon Oddershede Gregersen,
   and Joseph Tassarotti
   SPDX-License-Identifier: BSD-3-Clause OR LGPL-3.0-or-later *)

From iris.proofmode Require Import proofmode.
From pureficus.program_logic Require Import reasoning_rules.
From pureficus.language.effects Require Export heap atom.
From pureficus.language.worlds Require Export invariants.

(** A general interface for a lock.
This file is an adaptation of the homonym file from the Iris project. *)

Class lock := Lock {
  (** * Operations *)
  newlock : val;
  acquire : val;
  release : val;
  (** * Ghost state *)
  (** The assumptions about [Σ] *)
  lockG : gFunctors → Type;
  (** The assumptions about [Ψ] *)
  lockEC : ∀ `{!heapGS Σ, !heapES Σ, !invES Σ} {L : lockG Σ}, iEff Σ → Type;
  (** [name] is used to associate [locked] with [is_lock] *)
  lock_name : Type;
  (** * Predicates *)
  (** No namespace [N] parameter because we only expose program specs, which
  anyway have the full mask. *)
  is_lock `{!heapGS Σ, !heapES Σ, !invES Σ} {L : lockG Σ} (γ: lock_name) (lock: val) (R: iProp Σ) : iProp Σ;
  locked `{!heapGS Σ, !heapES Σ, !invES Σ} {L : lockG Σ} (γ: lock_name) : iProp Σ;
  (** * General properties of the predicates *)
  #[global] is_lock_persistent `{!heapGS Σ, !heapES Σ, !invES Σ} {L : lockG Σ} γ lk R ::
    Persistent (is_lock (L:=L) γ lk R);
  is_lock_iff `{!heapGS Σ, !heapES Σ, !invES Σ} {L : lockG Σ} γ lk R1 R2 :
    is_lock (L:=L) γ lk R1 -∗ ▷ □ (R1 ∗-∗ R2) -∗ is_lock (L:=L) γ lk R2;
  #[global] locked_timeless `{!heapGS Σ, !heapES Σ, !invES Σ} {L : lockG Σ}  γ ::
    Timeless (locked (L:=L) γ);
  locked_exclusive `{!heapGS Σ, !heapES Σ, !invES Σ} {L : lockG Σ} γ :
    locked (L:=L) γ -∗ locked (L:=L) γ -∗ False;
  (** * Program specs *)
  newlock_spec `{!heapGS Σ, !heapES Σ, !invES Σ} {L : lockG Σ} `{!lockEC (L:=L) Ψ} (R : iProp Σ) Φ :
    ▷ R -∗ ▷(∀ lk γ, is_lock (L:=L) γ lk R -∗ Φ lk) -∗ EWP newlock #() @ InvEn ⊤ <| ATOM (InvEn ⊤) Ψ |> {{ Φ }};
  acquire_spec `{!heapGS Σ, !heapES Σ, !invES Σ} {L : lockG Σ} `{!lockEC (L:=L) Ψ} γ lk R Φ :
    ▷ is_lock (L:=L) γ lk R -∗ ▷ (locked (L:=L) γ ∗ R -∗ Φ #()) -∗ EWP acquire lk @ InvEn ⊤ <| ATOM (InvEn ⊤) Ψ |> {{ Φ }};
  release_spec `{!heapGS Σ, !heapES Σ, !invES Σ} {L : lockG Σ} `{!lockEC (L:=L) Ψ} γ lk R Φ :
    ▷ (is_lock (L:=L) γ lk R ∗ locked (L:=L) γ ∗ R) -∗ ▷ (Φ #()) -∗ EWP release lk @ InvEn ⊤ <| ATOM (InvEn ⊤) Ψ |> {{ Φ }}
}.

Global Arguments newlock : simpl never.
Global Arguments acquire : simpl never.
Global Arguments release : simpl never.
Global Arguments is_lock : simpl never.
Global Arguments locked : simpl never.

Existing Class lockG.
Global Hint Mode lockG + + : typeclass_instances.
Global Hint Extern 0 (lockG _) => progress simpl : typeclass_instances.

Existing Class lockEC.
Global Hint Mode lockEC + + + + + - - : typeclass_instances.

Global Instance is_lock_contractive `{!heapGS Σ, !heapES Σ, !invES Σ, !lock, !lockG Σ} γ lk :
  Contractive (is_lock γ lk).
Proof.
  apply (contractive_internal_eq (PROP:=iProp Σ)).
  iIntros (P Q) "#HPQ". iApply prop_ext. iIntros "!>".
  iSplit; iIntros "H"; iApply (is_lock_iff with "H");
    iNext; iRewrite "HPQ"; auto.
Qed.

Global Instance is_lock_proper `{!heapGS Σ, !heapES Σ, !invES Σ, !lock, !lockG Σ} γ lk :
  Proper ((≡) ==> (≡)) (is_lock γ lk) := ne_proper _.
