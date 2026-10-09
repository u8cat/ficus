(* adequacy.v *)
(* This file is originally part of Hazel (program_logic/adequacy.v), and it
   has been modified for Ficus.

   Copyright (C) 2020-2024 Paulo Emílio de Vilhena and François Pottier
   Copyright (C) 2024-2026 Zichen Zhang, Simon Oddershede Gregersen,
   and Joseph Tassarotti
   SPDX-License-Identifier: LGPL-3.0-or-later

   Ficus is free software: you can redistribute it and/or modify it under
   the terms of the GNU Lesser General Public License as published by the
   Free Software Foundation, either version 3 of the License, or (at your
   option) any later version.

   Ficus is distributed in the hope that it will be useful, but WITHOUT ANY
   WARRANTY; without even the implied warranty of MERCHANTABILITY or FITNESS
   FOR A PARTICULAR PURPOSE. See the GNU Lesser General Public License for
   more details.

   You should have received a copy of the GNU Lesser General Public License
   along with Ficus. If not, see <https://www.gnu.org/licenses/>. *)

(* This theory shows that reasoning in terms of [EWP] is sound: at the end of a
   verification task, the derivation of an [EWP] assertion entails that the
   verified (complete) program is _safe_. This is a non-trivial property
   (not every program is safe); roughly, it says that the verified program
   either diverges or terminates with a value, but it never performs operations
   without meaning, such as calling a function with the wrong number of
   arguments or performing an unhandled effect. *)

From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Import iprop.
From iris.program_logic Require Import adequacy.
From ficus.program_logic Require Import reasoning_rules.
Import uPred.

(* ========================================================================== *)
(** * Adequacy. *)

Section adequacy.
  Context `{!heapGS Σ}.

  Local Lemma step_single_thread {e1 t2 κs} : step (Λ:=peff_lang) ([e1],tt) κs (t2,tt) →
    ∃ e2, t2 = [e2].
  Proof.
    inversion_clear 1.
    simplify_eq.
    rename select ([_]=_++_::_) into He.
    rename select (language.prim_step _ _ _ _ _ _) into Hstep.
    apply eq_comm, elt_eq_unit in He as (->&->&->).
    rename select (list (language.expr peff_lang)) into efs.
    destruct efs; last done.
    by eexists.
  Qed.

  Local Lemma nsteps_single_thread {n e1 t2 κs} : language.nsteps (Λ:=peff_lang) n ([e1],tt) κs (t2,tt) →
    ∃ e2, t2 = [e2].
  Proof.
    revert e1 t2 κs.
    induction n as [|n IHn] => e1 t2 κs Hnsteps;
    inversion_clear Hnsteps; first by eexists.
    rename select (step ([_],()) _ _) into Hstep.
    rename select (language.nsteps _ _ _ _) into Hnsteps.
    rename select (language.cfg peff_lang) into ρ2.
    destruct ρ2 as [t1' []].
    destruct (step_single_thread Hstep) as [e1' ->].
    eauto.
  Qed.

  Local Lemma nsteps_single_thread' {n e1 e2 t2 κs} : language.nsteps (Λ:=peff_lang) n ([e1],tt) κs (e2::t2,tt) →
    t2 = [].
  Proof.
    intros H.
    destruct (nsteps_single_thread H) as [e2' Heq].
    by inversion Heq.
  Qed.

  Local Lemma step_prim_step {e1 e2 κs} : step (Λ:=peff_lang) ([e1],tt) κs ([e2],tt) →
    prim_step e1 κs e2.
  Proof.
    inversion_clear 1. simplify_eq.
    rename select ([e1:expr]=@{list (language.expr peff_lang)} (_++_::_ : list expr)) into He1.
    rename select ([e2:expr]=@{list (language.expr peff_lang)} _++_::_++(_:list expr)) into He2.
    rename select (language.prim_step _ _ _ _ _ _) into Hstep.
    match goal with H : language.prim_step _ _ _ _ _ ?efs |- _ => destruct efs end; last done.
    rewrite right_id in He2.
    apply eq_comm, elt_eq_unit in He1 as (->&->&->).
    simpl in He2. inversion_clear He2.
    done.
  Qed.

  Local Lemma ewp_preservation n e1 e2 κs κs' ns Φ :
    language.nsteps n ([e1],tt) κs ([e2],tt) →
    state_interp tt ns (κs ++ κs') 0 -∗ £ n -∗ EWP e1 {{ Φ }}
    =⟨⊥⟩▷=∗^n
    state_interp tt (n+ns) κs' 0 ∗ EWP e2 {{ Φ }}.
  Proof.
    revert e1 e2 κs κs' ns Φ.
    induction n as [|n IH] => e1 e2 κs κs' ns Φ.
    {inversion_clear 1. iIntros "???". iFrame. }
    iIntros (Hsteps) "Hσ Hcred He".
    inversion_clear Hsteps as [|?? [t1' []] ??? Hstep Hsteps'].
    destruct (step_single_thread Hstep) as [e1' ->].
    apply step_prim_step in Hstep.
    rewrite !(ewp_unfold ⊥ ⊥ e1) /ewp_pre.
      destruct (to_val e1) as [ v          |] eqn:He;
    [|destruct (to_eff e1) as [(v, k')|] eqn:He'].
    - (* Impossible: value is irreducible *)
      inversion_clear Hstep. simplify_eq.
      apply fill_val in He as [-> ->].
      rename select (head_step _ _ _) into Hhead.
      apply val_head_stuck in Hhead.
      done.
    - (* Impossible: protocol is ⊥*)
      by destruct k'; iMod "He".
    - rewrite -[in (_++_)++_]assoc Nat.iter_succ.
      iMod ("He" with "Hσ") as "[_ He]".
      iDestruct "Hcred" as "[Hone Hcred]".
      iSpecialize ("He" with "[//] Hone").
      iMod "He". iModIntro. iNext. iMod "He". iModIntro.
      iDestruct "He" as "[Hσ He]".
      by iApply (IH with "Hσ Hcred He").
  Qed.
End adequacy.

(* ------------------------------------------------------------------------ *)
  (** Adequacy Theorem for [EWP]. *)

Theorem ewp_adequacy `{!heapGpreS Σ} e φ :
  (∀ `{!heapGS Σ} vs, primitive_proph vs ⊢ EWP e {{ v, ⌜ φ v ⌝ }}) →
    adequate NotStuck e () (λ v _, φ v).
Proof.
  intros Hwp.
  apply adequate_alt. intros t2 [] [n [κs Hnsteps]]%erased_steps_nsteps.
  destruct (nsteps_single_thread Hnsteps) as [e' ->].
  eapply (pure_soundness (PROP:=iProp Σ)).

  (* Allocate initial state *)
  eapply (step_wupdN_soundness _ n n).
  iIntros (Hupd) "Hcred".
  iMod (primitive_proph_init κs) as (Hproph) "[Hp Hproph]".
  set (HheapGS := HeapGS Σ Hupd Hproph).
  iAssert (state_interp () 0 κs 0) with "[$Hp]" as "Hσ".
  specialize (Hwp HheapGS).

  (* Remove modalities *)
  iDestruct (Hwp with "Hproph") as "Hwp'".
  iMod (wupd_ewp_inv ⊥ with "Hwp'") as "Hwp"; [set_solver..|].
  rewrite -[κs]right_id.
  iDestruct (ewp_preservation with "Hσ Hcred Hwp") as "H"; first done.
  iApply step_wupd_wupdN.
  iApply (step_wupdN_mono with "H").
  iIntros "[Hσ He']".

  rewrite !(ewp_unfold ⊥ ⊥ e') /ewp_pre.
      destruct (to_val e') as [ v          |] eqn:He;
    [|destruct (to_eff e') as [(v, k')|] eqn:He'].
  - iMod "He'" as "%Hv". iModIntro. iPureIntro.
    split.
    + intros v2 t2' Ht2. inversion Ht2. by simplify_option_eq.
    + intros e2 _ He2%list_elem_of_singleton. subst e2. left.
      by rewrite /= He.
  - by destruct k'; iMod "He'".
  - change (@nil (language.observation peff_lang)) with ([]++[] : list observation).
    iMod ("He'" with "Hσ") as "[%Hred He']".
    iModIntro. iPureIntro.
    split.
    + intros v2 t2' Ht2. inversion Ht2. by simplify_option_eq.
    + intros e2 _ He2%list_elem_of_singleton. subst e2. by right.
Qed.

(* ------------------------------------------------------------------------ *)
(** Corollary: Safety. *)

Corollary ewp_not_stuck `{!heapGpreS Σ} e Φ :
  (∀ `{!heapGS Σ} vs, primitive_proph vs  ⊢ EWP e {{ v, Φ v }}) →
    ∀ e', rtc erased_step ([e], ()) ([e'], ()) → not_stuck e' ().
Proof.
  intros Hewp ? Hstep.
  assert (adequate NotStuck e () (λ _ _, True)) as Hadequate.
  { apply ewp_adequacy =>? vs. iIntros "Hproph".
    iDestruct (Hewp _ vs with "Hproph") as "Hewp".
    iApply (ewp_mono with "Hewp"). by iIntros (?) "_". }
  eapply adequate_alt in Hadequate as [_ Hnot_stuck]; eauto.
  apply Hnot_stuck; auto.
  set_solver.
Qed.
