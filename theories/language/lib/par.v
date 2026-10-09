(* This file is originally part of Iris (heap_lang/lib/par.v), and it has been
   modified for Ficus.

   Copyright: Iris developers and contributors
   Copyright (C) 2025-2026 Zichen Zhang, Simon Oddershede Gregersen,
   and Joseph Tassarotti
   SPDX-License-Identifier: BSD-3-Clause OR LGPL-3.0-or-later *)

From iris.proofmode Require Import proofmode.
From ficus.program_logic Require Import reasoning_rules.
From ficus.language Require Export spawn.

Definition parN : namespace := nroot .@ "par".

Definition par : val :=
  λ: "e1" "e2",
    let: "handle" := spawn "e1" in
    let: "v2" := "e2" #() in
    let: "v1" := join "handle" in
    ("v1", "v2").
Notation "e1 ||| e2" := (par (λ: <>, e1)%E (λ: <>, e2)%E) : expr_scope.
Notation "e1 ||| e2" := (par (λ: <>, e1)%V (λ: <>, e2)%V) : val_scope.

Section proof.
Local Set Default Proof Using "Type*".
Context `{!heapGS Σ, !spawnG Σ, !heapES Σ, !invES Σ}.

(* Notice that this allows us to strip a later *after* the two Q have been
   brought together.  That is strictly stronger than first stripping a later
   and then merging them, as demonstrated by [tests/joining_existentials.v].
   This is why these are not Texan triples. *)
Lemma par_spec (Q1 Q2 : val → iProp Σ) (f1 f2 : val) Ψ (Φ : val → iProp Σ) `{!TCEffLe HEAP Ψ} :
  (EWP f1 #() @ InvEn ⊤ <| CONC (InvEn ⊤) Ψ |> {{ r, Q1 r }}) -∗
  (EWP f2 #() @ InvEn ⊤ <| CONC (InvEn ⊤) Ψ |> {{ r, Q2 r }}) -∗
  (▷ ∀ v1 v2, Q1 v1 ∗ Q2 v2 -∗ ▷ Φ (v1,v2)%V) -∗
  EWP par f1 f2 @ InvEn ⊤ <| CONC (InvEn ⊤) Ψ |> {{ Φ }}.
Proof.
  protocol_parameter Ψ.
  iIntros "Hf1 Hf2 HΦ". ewp_lam. ewp_pures.
  ewp_apply (spawn_spec parN with "Hf1") as (l) "Hl".
  ewp_pures. ewp_bind (f2 _).
  iApply (ewp_wand with "Hf2"). iIntros (v) "H2".
  ewp_pures.
  ewp_apply (join_spec with "[$Hl]") as (w) "H1".
  iSpecialize ("HΦ" with "[$H1 $H2]"). by ewp_pures.
Qed.

Lemma ewp_par (Q1 Q2 : val → iProp Σ) (e1 e2 : expr) Ψ (Φ : val → iProp Σ) `{!TCEffLe HEAP Ψ} :
  (EWP e1 @ InvEn ⊤ <| CONC (InvEn ⊤) Ψ |> {{ r, Q1 r }}) -∗
  (EWP e2 @ InvEn ⊤ <| CONC (InvEn ⊤) Ψ |> {{ r, Q2 r }}) -∗
  (▷ ∀ v1 v2, Q1 v1 ∗ Q2 v2 -∗ ▷ Φ (v1,v2)%V) -∗
  EWP (e1 ||| e2)%V @ InvEn ⊤ <| CONC (InvEn ⊤) Ψ |> {{ Φ }}.
Proof.
  protocol_parameter Ψ.
  iIntros "H1 H2 H".
  iApply (par_spec Q1 Q2 with "[H1] [H2] [H]"); [by ewp_pures..|auto].
Qed.
End proof.
