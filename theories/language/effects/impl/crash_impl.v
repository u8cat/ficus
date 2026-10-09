(* This file is part of Ficus.

   Copyright (C) 2025-2026 Zichen Zhang, Simon Oddershede Gregersen,
   and Joseph Tassarotti
   SPDX-License-Identifier: BSD-3-Clause OR LGPL-3.0-or-later *)

From iris.proofmode Require Import proofmode.
From ficus.program_logic Require Import reasoning_rules.
From ficus.language.effects Require Import state crash.
From ficus.language.effects.impl Require Import list_map proph_impl.

Definition crash_impl: val := λ: <>,
  Observe #().

Section verification.
  Context `{!heapGS Σ, !stateE Σ, !prophES Σ, !cbrwES Σ}.
  Implicit Types Φ: val → iProp Σ.

  Lemma crash_impl_spec R W Ψ Φ `{!TCEffLe (STATE γ) Ψ} :
    prophmap_inv γ -∗ (♦R) -∗
    (∀ x OBS, state γ x -∗ primitive_proph OBS -∗ R =⟨W⟩=∗ Φ #()) -∗
    EWP crash_impl #() @ W <| Ψ |> {{ Φ }}.
  Proof.
    protocol_parameter Ψ.
    iIntros "(%M & %OBS & %next & Hpp & Hghost & Hpm & %Hfilter & %Hlookup) HR HΦ".
    ewp_lam. ewp_pures.
    ewp_apply (ewp_observe with "Hpp") as (OBS') "[-> Hpp]".
    iApply ("HΦ" with "[$] [$]").
    iApply (postcrash_elim with "[$Hghost] [$]").
    iPureIntro.
    apply map_Forall_lookup. rewrite map_Forall_lookup in Hfilter.
    intros p vs Hp.
    by specialize (Hfilter p vs Hp) as ->.
  Qed.
End verification.
