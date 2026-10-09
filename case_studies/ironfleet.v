(* This file is part of Ficus.

   Copyright (C) 2025-2026 Zichen Zhang, Simon Oddershede Gregersen,
   and Joseph Tassarotti
   SPDX-License-Identifier: BSD-3-Clause OR LGPL-3.0-or-later *)

From ficus.rel_logic Require Import spec_ra.
From ficus.typing.system_f_distr Require Export soundness.

Definition yield : expr := StartNode #().

Lemma refines_yield_unit `{!relocGS Σ} Δ :
  ⊢ REL yield << #() : interp () Δ.
Proof.
  rewrite refines_eq /refines_def /=.
  iIntros (???) "Hs". rewrite /yield.
  ewp_pures.
  destruct is_main eqn:His_main.
  - ewp_apply ewp_start_node.
    { by ewp_pures. }
    by iFrame.
  - ewp_apply ewp_start_node_dummy.
    by iFrame.
Qed.

Lemma refines_unit_yield `{!relocGS Σ} Δ :
  ⊢ REL #() << yield  : interp () Δ.
Proof.
  rewrite refines_eq /refines_def /=.
  iIntros (?? ts) "Hs". rewrite /yield.
  iMod (spec_node_prot_start_node_gen ts ⊥ with "Hs") as "[Hs _]".
  ewp_pures.
  by iFrame.
Qed.

Lemma ctx_equiv_yield_unit addrs (Hnodup : NoDup addrs) Γ :
  let _ := Build_reloc_typingS addrs Hnodup in
  Γ ⊨@⟨close_off⟩ yield =ctx= #() : ().
Proof.
  split; apply (refines_sound_open #[relocΣ]) => ??.
  - iIntros "Hvalid_addrs_inv". iIntros (?) "_ /=". iApply (refines_yield_unit []).
  - iIntros "Hvalid_addrs_inv". iIntros (?) "_ /=". iApply (refines_unit_yield []).
Qed.
