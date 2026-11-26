(** Resources for tracking the specification program *)
(* This file is part of Ficus.

   Copyright (C) 2025-2026 Zichen Zhang, Simon Oddershede Gregersen,
   and Joseph Tassarotti
   SPDX-License-Identifier: BSD-3-Clause OR LGPL-3.0-or-later *)

From iris.proofmode Require Import proofmode.
From iris.algebra Require Import auth excl.
From iris.base_logic.lib Require Import ghost_map.
From iris.program_logic Require Import language.
From ficus.language Require Export peff_lang.
From ficus.rel_logic Require Export spec_gen.

Definition spec {Σ} (e₀ e : expr) : iProp Σ := ⌜rtc erased_step ([e₀], tt) ([e], tt)⌝.

Section theory.

  #[local] Lemma erased_step_fill_prim_step K e1 e2 κs :
    prim_step e1 κs e2 →
    language.erased_step ([fill K e1], ()) ([fill K e2], ()).
  Proof.
    intros Hstep.
    exists κs.
    eapply (language.step_atomic _ _ _ _ [] [] []) => /=; [done|done|].
    by eapply Ectx_prim_step'.
  Qed.

  #[global] Instance spec_ra_spec_gen `{!wupdGS Σ} e₀ : spec_gen (spec e₀).
  Proof.
    constructor.
    iIntros (???? Hstep Hs).
    iModIntro. iPureIntro. intros.
    eapply rtc_r ; [done|].
    eapply (erased_step_fill_prim_step []).
    apply Hstep.
  Qed.

End theory.

Lemma spec_init {Σ} e :
  ⊢@{iProp Σ} spec e e.
Proof. by iPureIntro. Qed.
