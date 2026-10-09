(** Logical relation is sound w.r.t. the contextual refinement. *)
(* This file is originally part of ReLoC (typing/soundness.v), and it has been
   modified for Ficus.

   Copyright: ReLoC developers and contributors
   Copyright (C) 2025-2026 Zichen Zhang, Simon Oddershede Gregersen,
   and Joseph Tassarotti
   SPDX-License-Identifier: BSD-3-Clause OR LGPL-3.0-or-later *)

From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre adequacy.
From ficus.rel_logic Require Export spec_ra adequacy.
From ficus.typing.system_f Require Export contextual_refinement.

Definition ObsType : type → Prop := λ τ, EqType τ ∧ UnboxedType τ.

Lemma logrel_adequate Σ `{!relocGpreS Σ} e e' τ :
  (∀ `{!relocGS Σ} Δ, ⊢ {Δ;∅} ⊨ e ≤log≤ e' : τ) →
  adequate NotStuck e () (λ v _, ∃ v',
        rtc erased_step ([e'], ()) ([of_val v'], ()) ∧ (EqType τ → v = v')).
Proof.
  intros Hlog.
  set (A := λ (Hr : relocGS Σ), interp τ []).
  eapply (refines_adequate Σ A); last first.
  - intros Hr. specialize (Hlog Hr []).
    revert Hlog. unfold A, bin_log_related.
    rewrite !fmap_empty. intros Hvs.
    iPoseProof Hvs as "H". iSpecialize ("H" $! ∅ with "[]").
    { iApply env_ltyped2_empty. }
    by rewrite !fmap_empty !subst_map_empty.
  - intros Hr v v'. unfold A. iIntros "Hvv".
    iIntros (Hτ). by iApply (eq_type_sound with "Hvv").
Qed.

Theorem logrel_typesafety Σ `{!relocGpreS Σ} e e' τ :
  (∀ `{!relocGS Σ} Δ, ⊢ {Δ;∅} ⊨ e ≤log≤ e : τ) →
  rtc erased_step ([e], ()) ([e'], ()) →
  not_stuck e' ().
Proof.
  intros Hlog ?.
  cut (adequate NotStuck e () (λ v _, ∃ v', rtc erased_step ([e], ()) ([of_val v'], ()) ∧ (EqType τ → v = v'))).
  { intros [_ Hns]. eapply (Hns [e']); eauto. set_solver. }
  eapply logrel_adequate; eauto.
Qed.

Theorem F_mu_typesafety e e' τ :
  ∅ ⊢ₜ e : τ →
  rtc erased_step ([e], ()) ([e'], ()) →
  is_Some (to_val e') ∨ reducible e' ().
Proof.
  intros.
  eapply (logrel_typesafety #[relocΣ]); eauto.
  intros. by apply fundamental.
Qed.

Lemma logrel_simul Σ `{!relocGpreS Σ} e e' τ v :
  (∀ `{!relocGS Σ} Δ, ⊢ {Δ;∅} ⊨ e ≤log≤ e' : τ) →
  rtc erased_step ([e], ()) ([of_val v], ()) →
  (∃ v', rtc erased_step ([e'], ()) ([of_val v'], ()) ∧ (ObsType τ → v = v')).
Proof.
  intros Hlog Hsteps.
  cut (adequate NotStuck e () (λ v _, ∃ v', rtc erased_step ([e'], ()) ([of_val v'],()) ∧ (EqType τ → v = v'))).
  { unfold ObsType. destruct 1; naive_solver. }
  eapply logrel_adequate; eauto.
Qed.

Lemma refines_sound_open Σ `{!relocGpreS Σ} Γ e e' τ :
  (∀ `{!relocGS Σ} Δ, ⊢ {Δ;Γ} ⊨ e ≤log≤ e' : τ) →
  Γ ⊨ e ≤ctx≤ e' : τ.
Proof.
  intros Hlog K b Htyped Hstep.
  assert (ObsType TBool).
  { repeat econstructor; eauto. }
  cut (∃ v', rtc erased_step ([fill_ctx K e'], ()) ([of_val v'], ()) ∧ (ObsType TBool  → #b = v')).
  { naive_solver. }
  eapply (logrel_simul Σ); last by apply Hstep.
  iIntros (???).
  iApply (bin_log_related_under_typed_ctx with "[]"); eauto.
  iModIntro. iIntros (?). iApply Hlog.
Qed.

Lemma refines_sound Σ `{!relocGpreS Σ} (e e': expr) τ :
  (∀ `{!relocGS Σ} Δ, ⊢ REL e << e' : (interp τ Δ)) →
  ∅ ⊨ e ≤ctx≤ e' : τ.
Proof.
  intros Hlog.
  eapply (refines_sound_open Σ).
  iIntros (? Δ vs).
  rewrite fmap_empty env_ltyped2_empty_inv.
  iIntros (->).
  rewrite !fmap_empty !subst_map_empty.
  iApply Hlog.
Qed.
