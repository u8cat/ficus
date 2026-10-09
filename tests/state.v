(* This file is part of Ficus.

   Copyright (C) 2025-2026 Zichen Zhang, Simon Oddershede Gregersen,
   and Joseph Tassarotti
   SPDX-License-Identifier: BSD-3-Clause OR LGPL-3.0-or-later *)

From iris.proofmode Require Import proofmode.
From iris.bi Require Import atomic.
From ficus.program_logic Require Import reasoning_rules.
From ficus.language.effects Require Import state.

Section demo.
  Context `{!heapGS Σ, !stateE Σ} (γ: gname).
  Let Ψ := STATE γ.
  Notation state := (state γ).

  Local Definition main: val := (λ: <>,
    Write #1;;
    Write (Read #() + #2);;
    Read #())%V.

  Theorem thm1: state #() -∗ EWP main #() <| Ψ |> {{v, ⌜v = #3⌝}}.
  Proof.
    iIntros "Hinit".
    ewp_lam.
    ewp_write.
    ewp_read.
    ewp_pures.
    ewp_write.
    ewp_read.
    eauto.
  Qed.

  Theorem thm2: state #() -∗ EWP main #() <| Ψ |> {{v, ⌜v = #3⌝}}.
  Proof.
    iIntros "Hinit".
    unfold main.
    ewp_pures.

    (*write #1*)
    ewp_apply (ewp_write with "Hinit") as "Hinit !>".
    ewp_pures.

    (*read #()*)
    ewp_apply (ewp_read with "Hinit") as "Hinit !>".
    ewp_pures.

    (*write #3*)
    ewp_apply (ewp_write with "Hinit") as "Hinit !>".
    ewp_pures.

    (*read #()*)
    ewp_apply (ewp_read with "Hinit") as "Hinit !>".
    auto.
  Qed.
End demo.

Print Assumptions thm1.
Print Assumptions thm2.
