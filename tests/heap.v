(* This file is part of Ficus.

   Copyright (C) 2025-2026 Zichen Zhang, Simon Oddershede Gregersen,
   and Joseph Tassarotti
   SPDX-License-Identifier: BSD-3-Clause OR LGPL-3.0-or-later *)

From iris.proofmode Require Import base ltac_tactics classes.
From iris.bi Require Import atomic.
From iris.base_logic Require Import invariants.
From ficus.program_logic Require Import reasoning_rules.
From ficus.language.effects Require Import heap atom.
From ficus.language.worlds Require Import invariants.

Section demo.
  Context `{!heapGS Σ, !heapES Σ}.
  Let Ψ := IRIS_HEAP.

  Local Definition e: expr :=
    (let: "x" := ref #5 in
    let: "y" := ref #3 in
    let: "z" := ref #0 in
    "z" <- !"x" + !"y";;
    "x" <- #1;;
    "y" <- !"z" + !"x";;
    (!"x", !"y", !"z"))%E.

  Theorem thm1 Φ: (Φ (#1,#9,#8)%V) -∗ EWP e <| Ψ |> {{Φ}}.
  Proof.
    iIntros "HΦ".
    unfold e.
    ewp_alloc lx as "Hx".
    ewp_alloc ly as "Hy".
    ewp_alloc lz as "Hz".
    ewp_pures.
    do 2 ewp_load.
    ewp_pures.
    do 2 ewp_store.
    do 2 ewp_load.
    ewp_pures.
    ewp_store.
    do 3 ewp_load.
    ewp_pures.
    iApply "HΦ".
  Qed.
End demo.


Section demo_inv.
  Context `{!heapGS Σ, !heapES Σ, !invES Σ}.
  Let Ψ := IRIS_HEAP.

  Local Definition e_inv (l : Z) : iProp Σ :=
    ∃ n : Z, l ↦ #n.

  Theorem thm2: ⊢ EWP let: "l" := ref #0 in "l" <- #2;; !"l" @ InvEn ⊤ <| ATOM (InvEn ⊤) Ψ |> {{v, True}}.
  Proof.
    iIntros. unfold e.
    ewp_alloc l as "Hl".
    ewp_pures.
    iMod (inv_alloc nroot (e_inv l) with "[$]") as "#Inv".

    iInv "Inv" as (n) ">Hl" "Hclose".
    ewp_store.
    iMod ("Hclose" with "[$Hl]") as "_". iModIntro. clear n.
    ewp_pures.

    iInv "Inv" as (n) ">Hl" "Hclose".
    ewp_load.
    by iMod ("Hclose" with "[$Hl]") as "_".
  Qed.
End demo_inv.

Print Assumptions thm1.
Print Assumptions thm2.
