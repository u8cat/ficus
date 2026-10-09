(* This file is part of Ficus.

   Copyright (C) 2026 Zichen Zhang, Simon Oddershede Gregersen,
   and Joseph Tassarotti
   SPDX-License-Identifier: BSD-3-Clause OR LGPL-3.0-or-later *)

From Stdlib Require Import Classical.

From iris.proofmode Require Import proofmode.
From iris.algebra Require Import list excl_auth.
From pureficus.program_logic Require Import reasoning_rules.
From pureficus.language.effects Require Export primproph.

Definition primproph_run : val := λ: "main",
  deep-try: "main" #() with
    effect λ: "args" "k",
      let: "eff" := Fst "args" in
      let: "val" := Snd "args" in
      if: "eff" = #EFF_OBSERVE then
        (Label #EFF_OBSERVE, "val");;
        "k" #()
      else
        "k" (do: "args")
  | return λ: "res", "res"
  end.

Local Existing Instances primprophES_inG primprophEpreS_inG.

Fixpoint future_observations (e : expr) (n : nat) (vs : list val) :=
  match n with
  | 0 => vs = []
  | S n =>
    (∃ K (v : val), rtc (restricted_prim_step (⊤∖{[Z.to_pos EFF_OBSERVE]}))
      e (fill K (Label #EFF_OBSERVE, v)%E) ∧
      ∃ vs', vs = v::vs'
      ∧ future_observations (fill K (#(), v)%E) n vs')
    ∨ ¬ (∃ K (v : val), rtc (restricted_prim_step (⊤∖{[Z.to_pos EFF_OBSERVE]}))
      e (fill K (Label #EFF_OBSERVE, v)%E)) ∧ vs = []
  end.

Lemma future_observations_exists e n :
  ∃ vs, future_observations e n vs.
Proof.
  revert e. induction n as [|n IH] => e; first by exists [].
  destruct (classic (∃ K (v : val), rtc (restricted_prim_step (⊤∖{[Z.to_pos EFF_OBSERVE]}))
      e (fill K (Label #EFF_OBSERVE, v)%E))) as [(K & v & Hobs) | Hnobs].
  - destruct (IH (fill K (#(), v)%E)) as [vs' Hfuture_obs].
    exists (v:: vs'). left. eauto 6.
  - exists []. right. auto.
Qed.

(*************** Begin LLM-generated code. ****************)
(*     Claude Opus 4.8 (1M context, xhigh, v2.1.177)      *)

(* For any deterministic relation, of two [rtc]-reducts of a common source one
   reduces to the other. *)
Local Lemma rtc_fun_prefix {A} (R : relation A) :
  (∀ x y, R x y → ∀ z, R x z → z = y) →
  ∀ a b c, rtc R a b → rtc R a c → rtc R b c ∨ rtc R c b.
Proof.
  intros Hdet a b c Hab. revert c.
  induction Hab as [a|a a' b Haa' Ha'b IH]; intros c Hac.
  - left. exact Hac.
  - apply rtc_inv in Hac as [->|(a'' & Haa'' & Ha''c)].
    + right. econstructor; eauto.
    + assert (a'' = a') as -> by (eapply Hdet; eauto). by apply IH.
Qed.

(* An irreducible state only [rtc]-reaches itself. *)
Local Lemma rtc_irred {A} (R : relation A) x y :
  (∀ z, ¬ R x z) → rtc R x y → x = y.
Proof. intros Hirr [->|(z & ? & ?)]%rtc_inv; [done | by exfalso; eapply Hirr]. Qed.

(* Hence the observation target cannot take a restricted step. *)
Local Lemma observe_irreducible K v e' :
  ¬ restricted_prim_step (⊤ ∖ {[Z.to_pos EFF_OBSERVE]})
       (fill K (Label #EFF_OBSERVE, Val v)) e'.
Proof.
  intros [_ Hlp].
  rewrite label_permitted_fill in Hlp; last done.
  by vm_compute in Hlp.
Qed.

(* [Label #EFF_OBSERVE] is a head redex: not a frame around a non-value. *)
Local Lemma observe_atomic f e' :
  to_val e' = None → (Label #EFF_OBSERVE)%E ≠ fill_frame f e'.
Proof.
  intros Hnv Heq. destruct f; simpl in Heq; try discriminate Heq.
  injection Heq as Heq. subst e'. discriminate Hnv.
Qed.

(* Unique decomposition: a fixed head redex pins down the evaluation context. *)
Local Lemma fill_redex_unique k1 k2 r :
  to_val r = None →
  (∀ f e', to_val e' = None → r ≠ fill_frame f e') →
  fill k1 r = fill k2 r → k1 = k2.
Proof.
  intros Hr Hatomic. revert k2.
  induction k1 as [|f1 k1 IH]; intros [|f2 k2] Heq; simpl in Heq.
  - done.
  - by destruct (Hatomic f2 (fill k2 r) (fill_not_val _ _ Hr) Heq).
  - by destruct (Hatomic f1 (fill k1 r) (fill_not_val _ _ Hr) (eq_sym Heq)).
  - assert (f1 = f2) as ->.
    { eapply (fill_frame_no_val_inj f1 f2 (fill k1 r) (fill k2 r));
        [by apply fill_not_val | by apply fill_not_val | exact Heq]. }
    f_equal. apply IH. by apply (inj (fill_frame f2)).
Qed.

(* The observation configuration determines both context and value. *)
Local Lemma observe_fill_unique K1 v1 K2 v2 :
  fill K1 (Label #EFF_OBSERVE, Val v1) = fill K2 (Label #EFF_OBSERVE, Val v2) →
  K1 = K2 ∧ v1 = v2.
Proof.
  intros Heq.
  assert (∀ K v, fill K (Label #EFF_OBSERVE, Val v)
                 = fill (K ++ [PairLCtx v]) (Label #EFF_OBSERVE)) as Hrw.
  { intros K v. by rewrite fill_app /=. }
  rewrite !Hrw in Heq.
  assert (K1 ++ [PairLCtx v1] = K2 ++ [PairLCtx v2]) as Heq'.
  { apply (fill_redex_unique _ _ (Label #EFF_OBSERVE));
      [done | by apply observe_atomic | exact Heq]. }
  apply app_inj_tail in Heq' as [HK Hf]. split; [exact HK | congruence].
Qed.

Lemma restricted_reachable_unique e K1 v1 K2 v2 :
  rtc (restricted_prim_step (⊤ ∖ {[Z.to_pos EFF_OBSERVE]})) e (fill K1 (Label #EFF_OBSERVE, Val v1)) →
  rtc (restricted_prim_step (⊤ ∖ {[Z.to_pos EFF_OBSERVE]})) e (fill K2 (Label #EFF_OBSERVE, Val v2)) →
  K1 = K2 ∧ v1 = v2.
Proof.
  intros H1 H2. apply observe_fill_unique.
  destruct (rtc_fun_prefix _ (restricted_prim_step_det _) _ _ _ H1 H2) as [Hp|Hp].
  - eapply rtc_irred; [intros ?; apply observe_irreducible | exact Hp].
  - symmetry. eapply rtc_irred; [intros ?; apply observe_irreducible | exact Hp].
Qed.
(**************** End LLM-generated code. *****************)

Definition primproph_inv `{!heapGS Σ, !primprophES Σ} (ms : nat) : iProp Σ :=
  ∃ (vs: list val) e n, own primproph_name (●E vs)
    ∗ snapshot (DfracOwn 1) (Z.to_pos EFF_OBSERVE) e
    ∗ TR n
    ∗ ⌜n ≤ ms⌝
    ∗ ⌜future_observations e (ms - n) vs⌝.

Lemma primproph_run_spec `{!heapGS Σ, !primprophEpreS Σ} (main : val) L W Ψ Φ:
  Z.to_pos EFF_OBSERVE ∈ L →
  labelEn L -∗
  (∀ (_: primprophES Σ) vs, labelEn (L∖{[Z.to_pos EFF_OBSERVE]}) -∗ primitive_proph vs -∗
    EWP main #() @ W <| {[EFF_OBSERVE]}∖>Ψ <+> OBSERVE |> {{ Φ }}) -∗
  EWP primproph_run main @ W <| Ψ |> {{ Φ }}.
Proof.
  iIntros (Hsubset) "Hlabel Hmain".
  ewp_lam.
  assert (L = {[Z.to_pos EFF_OBSERVE]} ∪ L ∖ {[Z.to_pos EFF_OBSERVE]}) as HL.
  { apply union_difference_singleton_L. set_solver. }
  rewrite [in labelEn _]HL labelEn_union; last set_solver.
  iDestruct "Hlabel" as "[Hl HL_minus_l]".
  iApply (ewp_snapshot_create with "Hl"); [done..|].
  iIntros (K) "Hss".
  iApply ewp_maxsteps; [done..|].
  iIntros (ms) "#Hmaxsteps".
  iMod TR_zero as "HTR".
  opose proof (future_observations_exists _ (ms - 0)) as [vs Hfuture_obs].
  iMod (own_alloc (●E vs ⋅ ◯E vs)) as (γ) "[Hproph● Hproph◯]".
  { apply excl_auth_valid. }
  set (Hprimproph := {| primproph_name:=γ |}).
  iAssert (primproph_inv ms) with "[Hss HTR Hproph●]" as "Inv".
  { iFrame. iPureIntro.
    split; last exact Hfuture_obs.
    lia. }
  iSpecialize ("Hmain" $! Hprimproph vs with "HL_minus_l [Hproph◯]").
  { rewrite primitive_proph_unseal. iFrame. }
  clear.

  ewp_pures.
  iApply (ewp_wupd ⊥).
  iApply (wupd_ewp ⊥).
  iDestruct (ewp_wupd_inv ⊥ with "Hmain") as "Hmain"; first world_solver.
  iMod (wupd_ewp_inv ⊥ with "Hmain") as "Hmain"; [world_solver..|].
  iModIntro.
  iApply (ewp_deep_try_with with "Hmain").
  iLöb as "IH".

  rewrite !{2}deep_handler_unfold. iSplit.
  - iIntros (y) "Hy". by ewp_pures.
  - iIntros (args k).
    rewrite !iEff_car_sum.
      iIntros "[HΨ|HΨ]".
      + rewrite iEff_car_filter.
        iDestruct "HΨ" as "[(%tag & %x & [-> %Htagfresh]) HΨ]".
        ewp_switch using solve_tag_neq. ewp_bind (do: _)%E.
        iApply ewp_do.
        iApply (monotonic_prot with "[-HΨ] HΨ").
        iIntros (w) "HΦ'".
        iApply ("HΦ'").
        iNext.
        by iApply "IH".
      + rewrite OBSERVE_eq. iDestruct "HΨ" as (v vs) "(-> & Hproph◯ & Hk)".
        ewp_bind (_ _)%E.
        iApply ewp_pure_step_tr; first apply restricted_prim_step_beta.
        iIntros "HTR1". simpl. ewp_switch.
        rewrite primitive_proph_unseal /primitive_proph_def.
        iDestruct "Inv" as (vs0 e n) "(Hproph● & Hss & HTR & %Hle & %Hfuture_obs)".
        iCombine "Hproph● Hproph◯" gives %->%excl_auth_agree_L.

        iApply ewp_ectx_freeze. iIntros (K).
        iApply (ewp_ectx_snapshot_steps with "Hss"); [done..|].
        iIntros (Hsteps) "Hss".
        destruct (decide (n = ms)) as [-> | Hne].
        { iApply ewp_ectx_timeout; auto. }
        destruct (ms - n) as [|ms_minus_n] eqn:Hms_minus_n; first (exfalso; lia).
        destruct Hfuture_obs as [(K0 & v0 & (Hsteps0 & vs' & -> & Hfuture_obs)) | [HFalse _]]; last first.
        { exfalso. apply HFalse.
          eexists (K++[AppRCtx _]), v.
          rewrite fill_app. exact Hsteps. }
        opose proof (restricted_reachable_unique _ _ _ (K++[AppRCtx _]) _ Hsteps0 _) as [??].
        { rewrite fill_app. exact Hsteps. }
        subst K0 v0.
        (* Destroy the snapshot to step over Label *)
        iApply (ewp_ectx_snapshot_destroy with "Hss"); [done..|].
        iIntros "Hl".
        ewp_apply (ewp_ectx_label with "Hl") as "Hl !>"; [done|set_solver|].
        (* Re-create the snapshot *)
        iApply (ewp_ectx_snapshot_create with "Hl"); [done..|].
        iIntros "Hss".
        iApply ewp_ectx_unfreeze.

        iMod (own_update_2 with "Hproph● Hproph◯") as "[Hproph● Hproph◯]".
        { apply excl_auth_update. }
        ewp_pures.
        iApply ("Hk" $! vs' with "[$Hproph◯ //]").
        iApply "IH". iNext.
        iCombine "HTR1 HTR" as "HTR".
        iFrame.
        iPureIntro. split; first lia.
        rewrite fill_app /= in Hfuture_obs.
        replace (ms_minus_n) with (ms - (1+n)) in Hfuture_obs by lia.
        exact Hfuture_obs.
Qed.
