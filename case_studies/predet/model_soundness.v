(* predet/model_soundness.v — the simulation relation and model soundness. *)
(* This file is part of Ficus.

   Copyright (C) 2026 Zichen Zhang, Simon Oddershede Gregersen,
   and Joseph Tassarotti
   SPDX-License-Identifier: BSD-3-Clause OR LGPL-3.0-or-later *)

(* The simulation relation [corr] and its preservation under the run-handler
   transitions, combining the Ficus- and PureFicus-side reductions (handlers /
   handlers_p) via the structural commutation (simulation). Run-handler files
   are [Require]d (not [Import]ed) so their unqualified Ficus/PureFicus
   language imports do not clash here; we use the [F.]/[P.] aliases from
   [defs]. *)

From stdpp Require Import binders strings.
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import language adequacy.
From case_studies.predet Require Import defs simulation.
From case_studies.predet Require handlers handlers_p.

Module Fnd := ficus.language.effects.nondet.
Module Fpr := ficus.language.effects.primproph.
Module FL := ficus.language.iris_language.
Module PL := pureficus.language.iris_language.

(* Forward direction of [wf] under evaluation contexts (complement of the
   [wf_fill_inv] in [simulation]). *)
Lemma wf_fill_frame f e : wfF f → wf e → wf (FS.fill_frame f e).
Proof. destruct f; cbn [FS.fill_frame]; autorewrite with wf; tauto. Qed.

Lemma wf_fill k e : wfK k → wf e → wf (FS.fill k e).
Proof.
  induction k as [|f k IH]; cbn [FS.fill]; first done.
  rewrite wfK_cons. intros [Hf Hk] He. apply wf_fill_frame; [done|]. by apply IH.
Qed.

(* [wf] is preserved by substitution of a well-formed value (it introduces no
   primitive Pick/Observe), hence by head steps. Plain structural induction. *)
Lemma wf_subst : ∀ e x v, wfV v → wf e → wf (FS.subst x v e).
Proof.
  apply (F.expr_ind'
    (λ e, ∀ x v, wfV v → wf e → wf (FS.subst x v e))
    (λ _, True) (λ _, True) (λ _, True)).
  all: intros; try exact I.
  all: cbn [FS.subst]; repeat case_decide; autorewrite with wf in *;
       destruct_and?; try contradiction; try done;
       repeat split; eauto.
Qed.

Lemma wf_subst' mx v e : wfV v → wf e → wf (FS.subst' mx v e).
Proof. destruct mx as [|x]; cbn [FS.subst']; [done | apply wf_subst]. Qed.

Lemma wfV_un_op_eval op v v' : FS.un_op_eval op v = Some v' → wfV v'.
Proof.
  destruct op, v as [l| | | | |]; try destruct l; cbn; intros H; simplify_eq;
    by autorewrite with wf.
Qed.

Lemma wfV_bin_op_eval op v1 v2 v' : FS.bin_op_eval op v1 v2 = Some v' → wfV v'.
Proof.
  rewrite /FS.bin_op_eval. case_decide as Hop.
  - intros Hbo; simplify_eq; by autorewrite with wf.
  - destruct v1 as [l1| | | | |], v2 as [l2| | | | |];
      try destruct l1; try destruct l2; destruct op; cbn;
      intros Hbo; simplify_eq; by autorewrite with wf.
Qed.

Lemma wf_head_step e e' : wf e → FS.head_step e [] e' → wf e'.
Proof.
  intros Hwf Hstep.
  inversion Hstep; subst; autorewrite with wf in *; destruct_and?;
    try contradiction; try done; try (repeat split; eauto; fail).
  - (* BetaS *) apply wf_subst'; [done|]. apply wf_subst'; [|done].
    by autorewrite with wf.
  - (* ContS *) apply wf_fill; [done|]. by autorewrite with wf.
  - (* UnOpS *) by eapply wfV_un_op_eval.
  - (* BinOpS *) by eapply wfV_bin_op_eval.
Qed.

(* The simulation relation at user-core points: the Ficus and PureFicus configs
   are the running handler stacks around a well-formed user expression [e] and
   its translation, with [b] the remaining entropy. *)
Definition corr (b : list bool) (F : F.expr) (P : P.expr) : Prop :=
  ∃ e, wf e ∧ F = handlers.HStack_F e ∧ P = handlers_p.HStack_P b (translate e).

(* Resolution of a [Pick] effect raised at the shallow handler: the Ficus side
   chooses [a]; the PureFicus side consumes the entropy head [a]; both resume the
   captured continuation [k0], and [corr] is preserved with the entropy advanced. *)
Lemma corr_pick (a : bool) (b' : list bool) (k0 : F.ectx) :
  wfK k0 →
  rtc handlers.Fstep_rel
      (handlers.HStack_F (F.Eff (F.PairV (F.LitV (F.LitInt Fnd.EFF_PICK)) (F.LitV F.LitUnit)) k0))
      (handlers.HStack_F (FS.fill k0 (F.Val (F.LitV (F.LitBool a)))))
  ∧ rtc PS.prim_step
      (handlers_p.HStack_P (a :: b')
         (translate (F.Eff (F.PairV (F.LitV (F.LitInt Fnd.EFF_PICK)) (F.LitV F.LitUnit)) k0)))
      (handlers_p.HStack_P b'
         (translate (FS.fill k0 (F.Val (F.LitV (F.LitBool a))))))
  ∧ corr b' (handlers.HStack_F (FS.fill k0 (F.Val (F.LitV (F.LitBool a)))))
            (handlers_p.HStack_P b' (translate (FS.fill k0 (F.Val (F.LitV (F.LitBool a)))))).
Proof.
  intros Hk. split; [|split].
  - apply handlers.pick_resolve_F.
  - rewrite tr_Eff trV_PairV !trV_LitV /=.
    rewrite translate_fill tr_Val trV_LitV /=.
    apply handlers_p.pick_resolve_P.
  - exists (FS.fill k0 (F.Val (F.LitV (F.LitBool a)))).
    split; [|done]. apply wf_fill; [done|]. by rewrite wf_Val.
Qed.

(* Resolution of an [Observe] effect: forwarded to the deep handler, which fires
   the primitive [Observe] / emits a [Label]; both resume [k0] with [#()] and
   leave the entropy [b] unchanged. *)
Lemma corr_observe (v : F.val) (b : list bool) (k0 : F.ectx) :
  wfV v → wfK k0 →
  rtc handlers.Fstep_rel
      (handlers.HStack_F (F.Eff (F.PairV (F.LitV (F.LitInt Fpr.EFF_OBSERVE)) v) k0))
      (handlers.HStack_F (FS.fill k0 (F.Val (F.LitV F.LitUnit))))
  ∧ rtc PS.prim_step
      (handlers_p.HStack_P b
         (translate (F.Eff (F.PairV (F.LitV (F.LitInt Fpr.EFF_OBSERVE)) v) k0)))
      (handlers_p.HStack_P b
         (translate (FS.fill k0 (F.Val (F.LitV F.LitUnit)))))
  ∧ corr b (handlers.HStack_F (FS.fill k0 (F.Val (F.LitV F.LitUnit))))
           (handlers_p.HStack_P b (translate (FS.fill k0 (F.Val (F.LitV F.LitUnit))))).
Proof.
  intros Hv Hk. split; [|split].
  - apply handlers.observe_resolve_F.
  - rewrite tr_Eff trV_PairV trV_LitV /=.
    rewrite translate_fill tr_Val trV_LitV /=.
    apply handlers_p.observe_resolve_P.
  - exists (FS.fill k0 (F.Val (F.LitV F.LitUnit))).
    split; [|done]. apply wf_fill; [done|]. by rewrite wf_Val.
Qed.

(* User-core (shared-fragment) step: a Ficus step of the user expression [e] is
   matched one-for-one by PureFicus on [translate e], lifted under the fixed
   handler stack; [corr] is preserved with the entropy unchanged. *)
Lemma corr_step (b : list bool) (e e' : F.expr) :
  wf e → FS.prim_step e [] e' →
  handlers.Fstep_rel (handlers.HStack_F e) (handlers.HStack_F e') ∧
  PS.prim_step (handlers_p.HStack_P b (translate e)) (handlers_p.HStack_P b (translate e')) ∧
  corr b (handlers.HStack_F e') (handlers_p.HStack_P b (translate e')).
Proof.
  intros Hwf Hstep.
  inversion Hstep as [k r r' Heq Heq' Hhead]. subst e e'.
  apply wf_fill_inv in Hwf as Hwf'; destruct Hwf' as [Hr Hk].
  split; [|split].
  - exists [].
    apply (FS.Ectx_prim_step'
             [F.TryWithCtx handlers.Hobs (F.Val handlers.Robs);
              F.TryWithCtx handlers.Hpick handlers.Rpick]
             _ [] _ (FS.fill k r) (FS.fill k r')); [reflexivity | reflexivity | exact Hstep].
  - apply (PS.Ectx_prim_step'
             [P.TryWithCtx handlers_p.Hobs_P (P.Val handlers_p.Robs_P);
              P.TryWithCtx (handlers_p.Hpick_P (PNR.encode_entropy b)) handlers_p.Rpick_P]
             _ _ (translate (FS.fill k r)) (translate (FS.fill k r')));
      [reflexivity | reflexivity |].
    apply translate_prim_step; [by apply wf_fill | exact Hhead].
  - exists (FS.fill k r'). split; [|done].
    apply wf_fill; [done|]. eapply wf_head_step; [exact Hr | exact Hhead].
Qed.

(* Termination: when the user program reduces to a value, both run-handler
   stacks return it; the PureFicus result is the translation of the Ficus one. *)
Lemma corr_return (b : list bool) (v : F.val) :
  rtc handlers.Fstep_rel (handlers.HStack_F (F.Val v)) (F.Val v) ∧
  rtc PS.prim_step (handlers_p.HStack_P b (translate (F.Val v))) (P.Val (translateV v)).
Proof.
  split.
  - apply handlers.return_F.
  - rewrite tr_Val. apply handlers_p.return_P.
Qed.

(* ========================================================================== *)
(** * Entropy-threaded PureFicus reachability and the segment transitions. *)

(* [Psync e0 e]: feeding entropy [choices ++ rest], PureFicus consumes exactly
   [choices] (the Pick choices made so far) and reaches the running stack at the
   translated user-core [e] with the leftover entropy [rest]. The universally
   quantified [rest] is what lets each Pick consume one boolean while the rest of
   the entropy stays generic, so the transitions below compose. *)
Definition Psync (e0 e : F.expr) : Prop :=
  ∃ choices, ∀ rest,
    rtc PS.prim_step (Hctx_P (choices ++ rest) (translate e0))
                     (handlers_p.HStack_P rest (translate e)).

Lemma Psync_init e0 : Psync e0 e0.
Proof. exists []. intros rest. apply handlers_p.Hctx_P_init. Qed.

Lemma Psync_step e0 e e' : wf e → FS.prim_step e [] e' → Psync e0 e → Psync e0 e'.
Proof.
  intros Hwf Hstep [choices Hc]. exists choices. intros rest.
  eapply rtc_r; [apply Hc|]. by eapply corr_step.
Qed.

Lemma Psync_pick e0 (a : bool) (w2 : F.val) (k0 : F.ectx) :
  Psync e0 (F.Eff (F.PairV (F.LitV (F.LitInt Fnd.EFF_PICK)) w2) k0) →
  Psync e0 (FS.fill k0 (F.Val (F.LitV (F.LitBool a)))).
Proof.
  intros [choices Hc]. exists (choices ++ [a]). intros rest.
  rewrite -app_assoc /=.
  etrans; [apply (Hc (a :: rest))|].
  rewrite tr_Eff trV_PairV !trV_LitV /=.
  rewrite translate_fill tr_Val trV_LitV /=.
  apply handlers_p.pick_resolve_P.
Qed.

Lemma Psync_observe e0 (v : F.val) (k0 : F.ectx) :
  Psync e0 (F.Eff (F.PairV (F.LitV (F.LitInt Fpr.EFF_OBSERVE)) v) k0) →
  Psync e0 (FS.fill k0 (F.Val (F.LitV F.LitUnit))).
Proof.
  intros [choices Hc]. exists choices. intros rest.
  etrans; [apply (Hc rest)|].
  rewrite tr_Eff trV_PairV trV_LitV /=.
  rewrite translate_fill tr_Val trV_LitV /=.
  apply handlers_p.observe_resolve_P.
Qed.

Lemma Pval_of_sync e0 (v : F.val) :
  Psync e0 (F.Val v) →
  ∃ b, rtc PS.prim_step (Hctx_P b (translate e0)) (P.Val (translateV v)).
Proof.
  intros [choices Hc]. exists (choices ++ []).
  etrans; [apply (Hc [])|]. apply (proj2 (corr_return [] v)).
Qed.

(* ========================================================================== *)
(** * Reflection of progress (PureFicus -> Ficus). *)

Lemma un_op_eval_reflect op v w :
  PS.un_op_eval (tr_un_op op) (translateV v) = Some w → ∃ v', FS.un_op_eval op v = Some v'.
Proof.
  destruct op, v as [l| | | | |]; try destruct l; cbn; intros H;
    try discriminate H; eauto.
Qed.

Lemma bin_op_eval_reflect op v1 v2 w :
  PS.bin_op_eval (tr_bin_op op) (translateV v1) (translateV v2) = Some w →
  ∃ v', FS.bin_op_eval op v1 v2 = Some v'.
Proof.
  rewrite /PS.bin_op_eval /FS.bin_op_eval.
  destruct op, v1 as [l1| | | | |], v2 as [l2| | | | |]; autorewrite with tr;
    try destruct l1; try destruct l2; cbn; intros H; try discriminate H; eauto.
Qed.

(* Nested inversion of translate-equations down to Ficus structure. Variable
   equalities are substituted (keeping the value abstract for un/bin-op
   reflection); equalities pinning a value shape (RecV/ContV/...) destruct it. *)
Ltac tr_inv :=
  repeat
    match goal with
    | H : P.Val _ = translate _ |- _ => symmetry in H
    | H : P.Eff _ _ = translate _ |- _ => symmetry in H
    | H : translate ?x = P.Val _ |- _ =>
        destruct (val_translate_inv _ _ H ltac:(by destruct_and?)) as (? & -> & ?); clear H
    | H : translate ?x = P.Eff _ _ |- _ =>
        destruct (eff_translate_inv _ _ _ H ltac:(by destruct_and?)) as (? & ? & -> & ? & ?); clear H
    | H : ?w = translateV ?u |- _ => symmetry in H
    | H : translateV ?u = ?w |- _ => is_var w; subst w
    | H : translateV ?u = P.RecV _ _ _ |- _ => destruct u; autorewrite with tr in H; simplify_eq
    | H : translateV ?u = P.ContV _ |- _ => destruct u; autorewrite with tr in H; simplify_eq
    | H : translateV ?u = P.PairV _ _ |- _ => destruct u; autorewrite with tr in H; simplify_eq
    | H : translateV ?u = P.InjLV _ |- _ => destruct u; autorewrite with tr in H; simplify_eq
    | H : translateV ?u = P.InjRV _ |- _ => destruct u; autorewrite with tr in H; simplify_eq
    | H : translateV ?u = P.LitV _ |- _ => destruct u; autorewrite with tr in H; simplify_eq
    | H : tr_base_lit ?l = _ |- _ => destruct l; cbn [tr_base_lit] in H; simplify_eq
    end.

Lemma head_step_reflect e e'' :
  wf e → PS.head_step (translate e) e'' → ∃ e', FS.head_step e [] e'.
Proof.
  intros Hwf Hstep.
  destruct e; autorewrite with tr in *; autorewrite with wf in Hwf;
    try (destruct Hwf; fail);
    try (inversion Hstep; fail);
    inversion Hstep; subst; tr_inv;
    try (eexists; econstructor; eauto; fail);
    try (match goal with
         | H : PS.un_op_eval _ _ = Some _ |- _ =>
             destruct (un_op_eval_reflect _ _ _ H) as [? ?]
         | H : PS.bin_op_eval _ _ _ = Some _ |- _ =>
             destruct (bin_op_eval_reflect _ _ _ _ H) as [? ?]
         end; eexists; econstructor; eauto; fail).
Qed.

(* Inversion of [translate] through a single PureFicus frame: the frame and hole
   reflect to Ficus ones. *)
Lemma fill_frame_reflect e fP X :
  wf e → translate e = PS.fill_frame fP X →
  ∃ f e0, e = FS.fill_frame f e0 ∧ translateF f = fP ∧ translate e0 = X.
Proof.
  intros Hwf Heq.
  destruct fP; cbn [PS.fill_frame] in Heq;
    destruct e; autorewrite with tr in Heq; try discriminate Heq;
    autorewrite with wf in Hwf; try (destruct Hwf; fail);
    simplify_eq; tr_inv;
    first
      [ (eexists (F.AppLCtx _), _; split; [reflexivity | split; by autorewrite with tr])
      | (eexists (F.AppRCtx _), _; split; [reflexivity | split; by autorewrite with tr])
      | (eexists F.DoCtx, _; split; [reflexivity | split; by autorewrite with tr])
      | (eexists (F.UnOpCtx _), _; split; [reflexivity | split; by autorewrite with tr])
      | (eexists (F.BinOpLCtx _ _), _; split; [reflexivity | split; by autorewrite with tr])
      | (eexists (F.BinOpRCtx _ _), _; split; [reflexivity | split; by autorewrite with tr])
      | (eexists (F.IfCtx _ _), _; split; [reflexivity | split; by autorewrite with tr])
      | (eexists (F.PairLCtx _), _; split; [reflexivity | split; by autorewrite with tr])
      | (eexists (F.PairRCtx _), _; split; [reflexivity | split; by autorewrite with tr])
      | (eexists F.FstCtx, _; split; [reflexivity | split; by autorewrite with tr])
      | (eexists F.SndCtx, _; split; [reflexivity | split; by autorewrite with tr])
      | (eexists F.InjLCtx, _; split; [reflexivity | split; by autorewrite with tr])
      | (eexists F.InjRCtx, _; split; [reflexivity | split; by autorewrite with tr])
      | (eexists (F.CaseCtx _ _), _; split; [reflexivity | split; by autorewrite with tr])
      | (eexists (F.TryWithCtx _ _), _; split; [reflexivity | split; by autorewrite with tr]) ].
Qed.

(* Inversion of [translate] through a PureFicus evaluation context. *)
Lemma decomp_reflect : ∀ kP e rP,
  wf e → translate e = PS.fill kP rP →
  ∃ k r, e = FS.fill k r ∧ translateK k = kP ∧ translate r = rP ∧ wf r.
Proof.
  intros kP. induction kP as [|fP kP IH]; intros e rP Hwf Heq; cbn [PS.fill] in Heq.
  - exists (@nil F.frame), e. cbn [FS.fill]. rewrite trK_nil. by repeat split.
  - destruct (fill_frame_reflect _ _ _ Hwf Heq) as (f & e0 & -> & Hf & Heq0).
    apply wf_fill_frame_inv in Hwf as [Hwf0 _].
    destruct (IH e0 rP Hwf0 Heq0) as (k & r & -> & Hk & Hr & Hwfr).
    exists (f :: k), r. cbn [FS.fill]. rewrite trK_cons Hf Hk.
    by repeat split.
Qed.

(* Semantics-level reducibility (existence of a step). *)
Definition Fred (e : F.expr) : Prop := ∃ e', FS.prim_step e [] e'.
Definition Pred (e : P.expr) : Prop := ∃ e', PS.prim_step e e'.

(* Reflection of reducibility: if [translate e] can step, so can [e]. *)
Lemma red_reflect e : wf e → Pred (translate e) → Fred e.
Proof.
  intros Hwf [P' Hstep].
  inversion Hstep as [kP rP rP' HeqP HeqP' Hhead].
  destruct (decomp_reflect kP e rP Hwf HeqP) as (k & r & -> & Hk & Hr & Hwfr).
  rewrite -Hr in Hhead.
  destruct (head_step_reflect r rP' Hwfr Hhead) as [r'' Hr''].
  exists (FS.fill k r''). by eapply (FS.Ectx_prim_step _ [] _ k r r'').
Qed.

(* Progress reflection: if the translation can progress (step / value / effect),
   so can the well-formed source. *)
Lemma progress_reflect e :
  wf e →
  (Pred (translate e) ∨ (∃ w, translate e = P.Val w) ∨ (∃ w k, translate e = P.Eff w k)) →
  (Fred e ∨ (∃ v, e = F.Val v) ∨ (∃ w k, e = F.Eff w k)).
Proof.
  intros Hwf [Hred | [[w Hval] | (w & k & Heff)]].
  - left. by apply red_reflect.
  - right; left. destruct (val_translate_inv _ _ Hval Hwf) as (v & -> & _). by exists v.
  - right; right. destruct (eff_translate_inv _ _ _ Heff Hwf) as (v & k0 & -> & _ & _).
    by exists v, k0.
Qed.

(* ========================================================================== *)
(** * not_stuck reflection at user-core points. *)

(* A reachable user-core point is not stuck on the Ficus side whenever its
   PureFicus image is: reducibility of the PureFicus stack reflects to the user
   core (reducible_HStack_P_inv), through the translation (progress_reflect),
   and back up the Ficus stack (reducible_HStack_F). *)
Lemma not_stuck_reflect (b : list bool) (e : F.expr) :
  wf e →
  @not_stuck PL.peff_lang (handlers_p.HStack_P b (translate e)) () →
  @not_stuck FL.peff_lang (handlers.HStack_F e) ().
Proof.
  intros Hwf Hns.
  assert (@reducible PL.peff_lang (handlers_p.HStack_P b (translate e)) ()) as Hred.
  { destruct Hns as [[v Hv]|]; [|done].
    unfold handlers_p.HStack_P in Hv; simpl in Hv; done. }
  right.
  apply handlers.reducible_HStack_F.
  assert (Pred (translate e)
          ∨ (∃ w, translate e = P.Val w)
          ∨ (∃ w k, translate e = P.Eff w k)) as Hprog.
  { destruct (handlers_p.reducible_HStack_P_inv b (translate e) Hred)
      as [Hstep | [[v Hv] | (w & k & He)]].
    - left. exact Hstep.
    - right; left. by exists v.
    - right; right. by exists w, k. }
  destruct (progress_reflect e Hwf Hprog) as [Hfred | [Hval | Heff]].
  - left. destruct Hfred as [e' He']. apply (handlers.Fstep_rel_reducible e e'). by exists [].
  - right; left. exact Hval.
  - right; right. exact Heff.
Qed.

(* ========================================================================== *)
(** * well-formed user step has empty observation + preserves wf. *)

Lemma wf_head_step_nil r κs r' : wf r → FS.head_step r κs r' → κs = [].
Proof.
  intros Hwf Hstep. inversion Hstep; subst; try reflexivity;
    autorewrite with wf in Hwf; done.
Qed.

Lemma wf_Fstep e e' : wf e → handlers.Fstep_rel e e' → FS.prim_step e [] e' ∧ wf e'.
Proof.
  intros Hwf [κs Hstep].
  inversion Hstep as [k r r' Heq Heq' Hhead]; subst.
  apply wf_fill_inv in Hwf as [Hr Hk].
  pose proof (wf_head_step_nil _ _ _ Hr Hhead) as ->.
  split.
  - by eapply (FS.Ectx_prim_step _ [] _ k r r').
  - apply wf_fill; [exact Hk|]. by eapply wf_head_step.
Qed.

(* ========================================================================== *)
(** * Single-thread adequacy plumbing (both languages: unit state, no forks). *)

Lemma F_step_single e t κ σ :
  step (Λ:=FL.peff_lang) ([e],()) κ (t,σ) → ∃ e', t = [e'] ∧ handlers.Fstep_rel e e'.
Proof.
  inversion 1 as [???? efs ?? He ? Hps]; simplify_eq.
  apply eq_comm, elt_eq_unit in He as (-> & -> & ->).
  destruct efs; last done.
  eexists. split; [reflexivity | by exists κ].
Qed.

Lemma F_erased_Fstep (ρ1 ρ2 : language.cfg FL.peff_lang) :
  rtc erased_step ρ1 ρ2 →
  ∀ e1, ρ1 = ([e1],()) → ∃ e2, ρ2 = ([e2], ()) ∧ rtc handlers.Fstep_rel e1 e2.
Proof.
  induction 1 as [ρ|ρa ρb ρc Hstep_e Hrtc IH]; intros e1 ->.
  - exists e1. split; [reflexivity | apply rtc_refl].
  - destruct Hstep_e as [κ Hstep]. destruct ρb as [t' []].
    destruct (F_step_single _ _ _ _ Hstep) as (e' & -> & HF).
    destruct (IH e' eq_refl) as (e2 & -> & Hrtc2).
    exists e2. split; [reflexivity | econstructor; [exact HF | exact Hrtc2]].
Qed.

Lemma P_Pstep_erased (e e' : P.expr) :
  PS.prim_step e e' → @erased_step PL.peff_lang ([e],()) ([e'],()).
Proof.
  intros Hstep. exists [].
  apply (@step_atomic PL.peff_lang _ _ _ e tt e' tt [] [] []);
    [reflexivity | reflexivity | exact Hstep].
Qed.

Lemma P_rtc_erased (e e' : P.expr) :
  rtc PS.prim_step e e' →
  rtc (@erased_step PL.peff_lang) ([e],()) ([e'],()).
Proof.
  induction 1 as [|x y z Hxy Hrtc IH]; [done|].
  econstructor; [apply P_Pstep_erased; exact Hxy | exact IH].
Qed.

Lemma P_reachable_not_stuck (e1 e2 : P.expr) (φ : P.val → unit → Prop) :
  @adequate PL.peff_lang NotStuck e1 tt φ →
  rtc PS.prim_step e1 e2 → @not_stuck PL.peff_lang e2 tt.
Proof.
  intros Had Hrtc.
  pose proof (proj1 (@adequate_alt PL.peff_lang NotStuck e1 tt φ) Had) as Had'.
  destruct (Had' [e2] tt (P_rtc_erased _ _ Hrtc)) as [_ Hns].
  apply Hns; [done | by left].
Qed.

Lemma P_reachable_result (e1 : P.expr) (φ : P.val → unit → Prop) w :
  @adequate PL.peff_lang NotStuck e1 tt φ →
  rtc PS.prim_step e1 (P.Val w) → φ w tt.
Proof.
  intros Had Hrtc.
  pose proof (proj1 (@adequate_alt PL.peff_lang NotStuck e1 tt φ) Had) as Had'.
  destruct (Had' [P.Val w] tt (P_rtc_erased _ _ Hrtc)) as [Hres _].
  by apply (Hres w []).
Qed.

(* ========================================================================== *)
(** * The safety invariant [Good] and its preservation. *)

Lemma trV_LitInt_inv (w : F.val) (z : Z) :
  translateV w = P.LitV (P.LitInt z) → w = F.LitV (F.LitInt z).
Proof.
  destruct w as [l| | | | |]; autorewrite with tr; intros H; try by simplify_eq.
  destruct l; cbn [tr_base_lit] in H; by simplify_eq.
Qed.

Lemma trV_PairV_inv (w : F.val) v1 v2 :
  translateV w = P.PairV v1 v2 → ∃ w1 w2, w = F.PairV w1 w2.
Proof. destruct w; autorewrite with tr; intros H; simplify_eq; eauto. Qed.

(* PureFicus reaches a stuck configuration from some entropy (used to discharge
   the unhandled-effect cases vacuously against the adequacy hypothesis). *)
Definition Pstuck (e0 : F.expr) : Prop :=
  ∃ b (P' : P.expr), rtc PS.prim_step (Hctx_P b (translate e0)) P'
          ∧ ¬ @not_stuck PL.peff_lang P' tt.

(* Pure-segment endpoints reachable from a synced corr point. *)
Definition GoodEnd (e0 End : F.expr) : Prop :=
  (∃ e, wf e ∧ End = handlers.HStack_F e ∧ Psync e0 e)
∨ (∃ v, End = F.Val v ∧ Psync e0 (F.Val v))
∨ (∃ k0 w2, wfK k0 ∧ End = handlers.PickState k0
            ∧ Psync e0 (F.Eff (F.PairV (F.LitV (F.LitInt Fnd.EFF_PICK)) w2) k0))
∨ (∃ k0 v, wfK k0 ∧ End = handlers.ResolveState k0 v
            ∧ Psync e0 (F.Eff (F.PairV (F.LitV (F.LitInt Fpr.EFF_OBSERVE)) v) k0)).

Definition Good (e0 F : F.expr) : Prop :=
  (∃ End, rtc FL.pure_prim_step F End ∧ GoodEnd e0 End) ∨ Pstuck e0.

(* A non-pair effect payload gets stuck at the handler's [Fst], hence [Pstuck]. *)
Lemma nonpair_Pstuck e0 (w : F.val) (k0 : F.ectx) :
  (∀ v1 v2, w ≠ F.PairV v1 v2) → Psync e0 (F.Eff w k0) → Pstuck e0.
Proof.
  intros Hnp [choices Hc].
  destruct (handlers_p.nonpair_stuck_P [] (translateV w) (translateK k0))
    as (P' & HP' & Hnv & Hirr).
  { intros v1 v2 Hcc. destruct (trV_PairV_inv _ _ _ Hcc) as (w1 & w2 & ->).
    by apply (Hnp w1 w2). }
  exists (choices ++ []), P'. split.
  - etrans; [apply (Hc [])|]. rewrite tr_Eff. exact HP'.
  - intros [Hval|Hred].
    + assert (@to_val PL.peff_lang P' = None) as Hnv' by exact Hnv.
      rewrite Hnv' in Hval. by destruct Hval.
    + destruct Hred as (κ & e' & σ' & efs & Hps). by eapply Hirr.
Qed.

(* An effect whose tag is neither PICK nor OBSERVE forwards/gets stuck on the
   PureFicus side, hence [Pstuck]. *)
Lemma eff_Pstuck e0 (w : F.val) (k0 : F.ectx) :
  (∀ v2, w ≠ F.PairV (F.LitV (F.LitInt Fnd.EFF_PICK)) v2) →
  (∀ v2, w ≠ F.PairV (F.LitV (F.LitInt Fpr.EFF_OBSERVE)) v2) →
  Psync e0 (F.Eff w k0) → Pstuck e0.
Proof.
  intros Hp Ho Hsync.
  destruct w as [l|f x eb|w1 w2|w1|w1|k'].
  3: { (* PairV w1 w2 — forwarded to a stuck Eff *)
    destruct Hsync as [choices Hc].
    assert (w1 ≠ F.LitV (F.LitInt Fnd.EFF_PICK)) as Hp1 by (intros ->; by apply (Hp w2)).
    assert (w1 ≠ F.LitV (F.LitInt Fpr.EFF_OBSERVE)) as Ho1 by (intros ->; by apply (Ho w2)).
    destruct (handlers_p.forward_phase_P [] (translateV w1) (translateV w2) (translateK k0))
      as [K HK].
    { intros Hcc. apply Hp1. exact (trV_LitInt_inv _ _ Hcc). }
    { intros Hcc. apply Ho1. exact (trV_LitInt_inv _ _ Hcc). }
    exists (choices ++ []), (P.Eff (P.PairV (translateV w1) (translateV w2)) K).
    split.
    - etrans; [apply (Hc [])|]. rewrite tr_Eff trV_PairV. exact HK.
    - intros [Hval|Hred].
      + destruct Hval as [v Hv]. cbn in Hv. discriminate.
      + destruct Hred as (κ & e' & σ' & efs & Hps). by eapply PL.eff_irreducible. }
  (* the five non-pair payloads *)
  all: refine (nonpair_Pstuck e0 _ k0 _ Hsync); intros ? ? Hd; discriminate.
Qed.

Lemma Good_init e0 : wf e0 → Good e0 (Hctx_F e0).
Proof.
  intros Hwf. left. exists (handlers.HStack_F e0).
  split; [apply handlers.Hctx_F_init|].
  left. exists e0. split; [exact Hwf | split; [reflexivity | apply Psync_init]].
Qed.

(* [Good] is preserved by every Ficus step of the running handler stack. *)
Lemma Good_preserved e0 F F3 : Good e0 F → handlers.Fstep_rel F F3 → Good e0 F3.
Proof.
  intros [(End & Hpure & Hend) | Hstuck] Hstep; [|by right].
  apply rtc_inv in Hpure as [-> | (Fp & Hp & Hpure')].
  2: { assert (F3 = Fp) as -> by (eapply handlers.pure_step_unique; eauto).
       left. by exists End. }
  destruct Hend as [ (e & Hwf & -> & Hsync)
                   | [ (v & -> & Hsync)
                   | [ (k0 & w2 & Hk0 & -> & Hsync)
                     | (k0 & v & Hk0 & -> & Hsync) ]]].
  - (* corr point [HStack_F e] *)
    destruct (F.to_val e) as [v|] eqn:Hv.
    { assert (e = F.Val v) as -> by (symmetry; exact (F.of_to_val _ _ Hv)).
      pose proof (handlers.return_F_pure v) as Hret.
      apply rtc_inv in Hret as [Hbad | (Fp & Hp & Hret')].
      { exfalso. unfold handlers.HStack_F in Hbad. discriminate. }
      assert (F3 = Fp) as -> by (eapply handlers.pure_step_unique; eauto).
      left. exists (F.Val v). split; [exact Hret'|]. right; left. by exists v. }
    destruct (F.to_eff e) as [[w k0]|] eqn:He.
    { assert (e = F.Eff w k0) as -> by (symmetry; exact (F.of_to_eff _ _ _ He)).
      autorewrite with wf in Hwf. destruct Hwf as [Hwfw Hk0].
      destruct w as [l|f x eb|w1 w2|w1|w1|k'].
      3: {
        destruct (decide (w1 = F.LitV (F.LitInt Fnd.EFF_PICK))) as [->|Hp1].
        { pose proof (handlers.pick_phase1 k0 w2) as Hph.
          apply rtc_inv in Hph as [Hbad | (Fp & Hp & Hph')].
          { exfalso. unfold handlers.HStack_F, handlers.PickState in Hbad. discriminate. }
          assert (F3 = Fp) as -> by (eapply handlers.pure_step_unique; eauto).
          left. exists (handlers.PickState k0). split; [exact Hph'|].
          right; right; left. exists k0, w2. split; [exact Hk0 | by split]. }
        destruct (decide (w1 = F.LitV (F.LitInt Fpr.EFF_OBSERVE))) as [->|Ho1].
        { pose proof (handlers.observe_phase1 k0 w2) as Hph.
          apply rtc_inv in Hph as [Hbad | (Fp & Hp & Hph')].
          { exfalso. unfold handlers.HStack_F, handlers.ResolveState in Hbad. discriminate. }
          assert (F3 = Fp) as -> by (eapply handlers.pure_step_unique; eauto).
          left. exists (handlers.ResolveState k0 w2). split; [exact Hph'|].
          right; right; right. exists k0, w2. split; [exact Hk0 | by split]. }
        right. eapply (eff_Pstuck e0 (F.PairV w1 w2) k0); [| | exact Hsync].
        - intros v2 Hcc. injection Hcc as Hcc1 _. by apply Hp1.
        - intros v2 Hcc. injection Hcc as Hcc1 _. by apply Ho1. }
      all: right; refine (nonpair_Pstuck e0 _ k0 _ Hsync); intros ?? Hd; discriminate. }
    destruct (handlers.hstack_step_inv e F3 Hstep)
      as [(v & Hev) | [(w & k & Hev) | (e' & Hstep' & ->)]].
    { rewrite Hev in Hv. cbn in Hv. discriminate. }
    { rewrite Hev in He. cbn in He. discriminate. }
    destruct (wf_Fstep _ _ Hwf Hstep') as [Hps Hwf'].
    left. exists (handlers.HStack_F e'). split; [apply rtc_refl|].
    left. exists e'. split; [exact Hwf' | split; [reflexivity|]].
    eapply Psync_step; [exact Hwf | exact Hps | exact Hsync].
  - (* value: irreducible *)
    exfalso.
    assert (@reducible FL.peff_lang (F.Val v) ()) as Hred
      by (eapply (handlers.Fstep_rel_reducible _ F3); exact Hstep).
    apply reducible_not_val in Hred. cbn in Hred. discriminate.
  - (* PickState branch *)
    destruct (handlers.PickState_step k0 F3 Hstep) as [a ->].
    left. exists (handlers.HStack_F (FS.fill k0 (F.Val (F.LitV (F.LitBool a))))).
    split; [apply handlers.pick_phase3|].
    left. exists (FS.fill k0 (F.Val (F.LitV (F.LitBool a)))).
    split; [apply wf_fill; [exact Hk0 | by rewrite wf_Val] |].
    split; [reflexivity|]. by eapply Psync_pick.
  - (* ResolveState branch *)
    rewrite (handlers.resolve_step k0 v F3 Hstep).
    left. exists (handlers.HStack_F (FS.fill k0 (F.Val (F.LitV F.LitUnit)))).
    split; [apply handlers.observe_phase3|].
    left. exists (FS.fill k0 (F.Val (F.LitV F.LitUnit))).
    split; [apply wf_fill; [exact Hk0 | by rewrite wf_Val] |].
    split; [reflexivity|]. by eapply Psync_observe.
Qed.

Lemma Good_rtc e0 x F2 : rtc handlers.Fstep_rel x F2 → Good e0 x → Good e0 F2.
Proof.
  induction 1 as [|x y F2 Hstep Hrtc IH]; [done|].
  intros Hx. apply IH. by eapply Good_preserved.
Qed.

(* ========================================================================== *)
(** * Safety transfer and the model-soundness theorem. *)

Section safety.
  Context (e0 : F.expr) (φ : P.val → Prop).
  Hypothesis Hyp :
    ∀ b, @adequate PL.peff_lang NotStuck (Hctx_P b (translate e0)) tt (λ v _, φ v).

  (* Any [Good] Ficus state is not stuck, and any value it reaches translates
     to a postcondition-satisfying PureFicus value. *)
  Lemma Good_safe F :
    Good e0 F →
    @not_stuck FL.peff_lang F () ∧ (∀ v, F = F.Val v → φ (translateV v)).
  Proof.
    intros [(End & Hpure & Hend) | (b & P' & HrtcP & Hns)].
    - apply rtc_inv in Hpure as [-> | (Fp & Hp & Hpure')].
      + destruct Hend as [ (e & Hwf & -> & Hsync)
                         | [ (v & -> & Hsync)
                         | [ (k0 & w2 & Hk0 & -> & Hsync)
                           | (k0 & v & Hk0 & -> & Hsync) ]]].
        * split.
          { destruct Hsync as [choices Hc].
            apply (not_stuck_reflect [] e Hwf).
            eapply P_reachable_not_stuck; [apply (Hyp (choices ++ []))|apply (Hc [])]. }
          intros v Hv. exfalso. unfold handlers.HStack_F in Hv. discriminate.
        * split.
          { left. exists v. reflexivity. }
          intros v' Hv'. injection Hv' as <-.
          destruct (Pval_of_sync e0 v Hsync) as [b Hb].
          exact (P_reachable_result _ _ _ (Hyp b) Hb).
        * split; [right; apply handlers.PickState_reducible|].
          intros v Hv. exfalso. unfold handlers.PickState in Hv. discriminate.
        * split; [right; apply handlers.ResolveState_reducible|].
          intros v0 Hv. exfalso. unfold handlers.ResolveState in Hv. discriminate.
      + split.
        { right. apply (handlers.Fstep_rel_reducible F Fp), handlers.pure_Fstep, Hp. }
        intros v Hv. subst F. exfalso.
        exact (FL.val_not_pure' v (F.Val v) Fp eq_refl Hp).
    - exfalso. apply Hns.
      exact (P_reachable_not_stuck _ _ _ (Hyp b) HrtcP).
  Qed.
End safety.

(* ========================================================================== *)
(** * Model soundness: verifying every predetermined PureFicus instance implies
   safety + result of the nondeterministic Ficus program. *)
Theorem model_soundness (e : F.expr) (φ : P.val → Prop) :
  wf e →
  (∀ b : list bool, @adequate PL.peff_lang NotStuck (Hctx_P b (translate e)) tt (λ v _, φ v)) →
  @adequate FL.peff_lang NotStuck (Hctx_F e) tt (λ v _, φ (translateV v)).
Proof.
  intros Hwf Hyp.
  apply (proj2 (@adequate_alt FL.peff_lang NotStuck (Hctx_F e) tt (λ v _, φ (translateV v)))).
  intros t2 σ2 Herased.
  destruct (F_erased_Fstep _ _ Herased (Hctx_F e) eq_refl) as (e2 & Heq & Hrtc).
  injection Heq as -> ->.
  pose proof (Good_rtc e (Hctx_F e) e2 Hrtc (Good_init e Hwf)) as Hgood.
  pose proof (Good_safe e φ Hyp e2 Hgood) as [Hns Hres].
  split.
  - intros v2 t2' Heq. injection Heq as He2 _. apply Hres. exact He2.
  - intros e3 _ Hin. apply list_elem_of_singleton in Hin as ->. exact Hns.
Qed.
