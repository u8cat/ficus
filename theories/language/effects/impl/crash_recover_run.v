(* This file is part of Ficus.

   Copyright (C) 2025-2026 Zichen Zhang, Simon Oddershede Gregersen,
   and Joseph Tassarotti
   SPDX-License-Identifier: BSD-3-Clause OR LGPL-3.0-or-later *)

(* Handle effect [CRASH].
The expression will be re-evaluated from the beginning after a crash: each
round runs [crash_stop_run], and a crashed round ([NONE]) is followed by a new
round. *)

From iris.proofmode Require Import proofmode.
From ficus.program_logic Require Import reasoning_rules.
From ficus.language.effects Require Import state.
From ficus.language.effects Require Export crash.
From ficus.language.effects.impl Require Import crash_stop_run.

Definition crash_recover_run: val :=  rec: "f" "main" :=
  match: crash_stop_run "main" with
    NONE => "f" "main"
  | SOME "res" => "res"
  end.

Section v.
  Context `{!heapGS Σ, !stateE Σ, !prophEpreS Σ}.
  Context (R: iProp Σ).
  Notation CRASH := (CRASH (♦R)).

  Lemma crash_recover_run_spec (main: val) OBS Ψ Φ `{!TCEffLe (STATE γ) Ψ}  :
    R -∗ state γ #() -∗ primitive_proph OBS -∗
    □ (∀ _: prophES Σ, R -∗ EWP main #() <|
      {[EFF_CRASH; EFF_NEWPROPH; EFF_RESOLVE_PROPH]}∖>Ψ<+>
      CRASH <+> NEWPROPH <+> RESOLVE_PROPH
    |> {{ Φ }}) -∗
    EWP crash_recover_run main <| Ψ |> {{ Φ }}.
  Proof.
    protocol_parameter Ψ.
    iIntros "HR Hpm Hpp #Hmain".
    (* generalize [state #()] *)
    assert (∃ x, #()=x) as [state0 Hstate0] by eauto.
    iEval (rewrite Hstate0) in "Hpm". clear Hstate0.
    iLöb as "IHf" forall (state0 OBS). ewp_rec.
    ewp_bind (crash_stop_run main).
    iApply (ewp_wand with "[HR Hpm Hpp]").
    { iApply (crash_stop_run_spec R with "Hpm Hpp").
      iIntros (HprophES). by iApply "Hmain". }
    iIntros (v) "[(-> & HR & %state' & %OBS' & Hpm & Hpp) | Hv]".
    - (* the round crashed: start a new round *)
      ewp_pures.
      iApply ("IHf" $! state' OBS' with "HR Hpm Hpp").
    - (* the round returned *)
      iMod "Hv" as (v') "[-> HΦ]".
      by ewp_pures.
  Qed.
End v.
