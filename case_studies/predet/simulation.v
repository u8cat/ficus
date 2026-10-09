(* predet/simulation.v — structural commutation of [translate]. *)
(* This file is part of Ficus.

   Copyright (C) 2026 Zichen Zhang, Simon Oddershede Gregersen,
   and Joseph Tassarotti
   SPDX-License-Identifier: BSD-3-Clause OR LGPL-3.0-or-later *)

(* Structural commutation of [translate] with the shared-fragment operational
   semantics, plus [wf] computation/closure and value reflection. Depends only
   on [defs]. *)

From stdpp Require Import binders strings.
From iris.proofmode Require Import proofmode.
From case_studies.predet Require Import defs.

(* ========================================================================== *)
(** * Commutation with [subst] and [fill]. *)

Lemma translate_subst : ∀ e x v,
  translate (FS.subst x v e) = PS.subst x (translateV v) (translate e).
Proof.
  apply (F.expr_ind'
    (λ e, ∀ x v, translate (FS.subst x v e) = PS.subst x (translateV v) (translate e))
    (λ _, True) (λ _, True) (λ _, True)).
  all: intros; cbn; repeat (case_decide; cbn); try done; try (f_equal; auto); auto.
Qed.

Lemma translate_subst' mx v e :
  translate (FS.subst' mx v e) = PS.subst' mx (translateV v) (translate e).
Proof. destruct mx as [|x]; cbn; [done | apply translate_subst]. Qed.

Lemma translate_fill_frame f e :
  translate (FS.fill_frame f e) = PS.fill_frame (translateF f) (translate e).
Proof. destruct f; cbn; reflexivity. Qed.

Fixpoint translate_fill k e :
  translate (FS.fill k e) = PS.fill (translateK k) (translate e).
Proof.
  destruct k as [|f k]; cbn; first reflexivity.
  rewrite translate_fill_frame translate_fill. reflexivity.
Qed.

(* ========================================================================== *)
(** * Per-constructor computation rules (rewrite DB [tr]). *)

(* Expressions. *)
Lemma tr_Val v : translate (F.Val v) = P.Val (translateV v).
Proof. reflexivity. Qed.
Lemma tr_Do e : translate (F.Do e) = P.Do (translate e).
Proof. reflexivity. Qed.
Lemma tr_Eff v k : translate (F.Eff v k) = P.Eff (translateV v) (translateK k).
Proof. reflexivity. Qed.
Lemma tr_TryWith e1 e2 e3 :
  translate (F.TryWith e1 e2 e3) = P.TryWith (translate e1) (translate e2) (translate e3).
Proof. reflexivity. Qed.
Lemma tr_Var x : translate (F.Var x) = P.Var x.
Proof. reflexivity. Qed.
Lemma tr_Rec f x e : translate (F.Rec f x e) = P.Rec f x (translate e).
Proof. reflexivity. Qed.
Lemma tr_App e1 e2 : translate (F.App e1 e2) = P.App (translate e1) (translate e2).
Proof. reflexivity. Qed.
Lemma tr_UnOp op e : translate (F.UnOp op e) = P.UnOp (tr_un_op op) (translate e).
Proof. reflexivity. Qed.
Lemma tr_BinOp op e1 e2 :
  translate (F.BinOp op e1 e2) = P.BinOp (tr_bin_op op) (translate e1) (translate e2).
Proof. reflexivity. Qed.
Lemma tr_If e0 e1 e2 :
  translate (F.If e0 e1 e2) = P.If (translate e0) (translate e1) (translate e2).
Proof. reflexivity. Qed.
Lemma tr_Pair e1 e2 : translate (F.Pair e1 e2) = P.Pair (translate e1) (translate e2).
Proof. reflexivity. Qed.
Lemma tr_Fst e : translate (F.Fst e) = P.Fst (translate e).
Proof. reflexivity. Qed.
Lemma tr_Snd e : translate (F.Snd e) = P.Snd (translate e).
Proof. reflexivity. Qed.
Lemma tr_InjL e : translate (F.InjL e) = P.InjL (translate e).
Proof. reflexivity. Qed.
Lemma tr_InjR e : translate (F.InjR e) = P.InjR (translate e).
Proof. reflexivity. Qed.
Lemma tr_Case e0 e1 e2 :
  translate (F.Case e0 e1 e2) = P.Case (translate e0) (translate e1) (translate e2).
Proof. reflexivity. Qed.
Lemma tr_Pick : translate F.Pick = P.Val (P.LitV P.LitUnit).
Proof. reflexivity. Qed.
Lemma tr_Observe e : translate (F.Observe e) = P.Do (translate e).
Proof. reflexivity. Qed.

(* Values. *)
Lemma trV_LitV l : translateV (F.LitV l) = P.LitV (tr_base_lit l).
Proof. reflexivity. Qed.
Lemma trV_RecV f x e : translateV (F.RecV f x e) = P.RecV f x (translate e).
Proof. reflexivity. Qed.
Lemma trV_PairV v1 v2 : translateV (F.PairV v1 v2) = P.PairV (translateV v1) (translateV v2).
Proof. reflexivity. Qed.
Lemma trV_InjLV v : translateV (F.InjLV v) = P.InjLV (translateV v).
Proof. reflexivity. Qed.
Lemma trV_InjRV v : translateV (F.InjRV v) = P.InjRV (translateV v).
Proof. reflexivity. Qed.
Lemma trV_ContV k : translateV (F.ContV k) = P.ContV (translateK k).
Proof. reflexivity. Qed.

(* Frames. *)
Lemma trF_AppLCtx v : translateF (F.AppLCtx v) = P.AppLCtx (translateV v).
Proof. reflexivity. Qed.
Lemma trF_AppRCtx e : translateF (F.AppRCtx e) = P.AppRCtx (translate e).
Proof. reflexivity. Qed.
Lemma trF_DoCtx : translateF F.DoCtx = P.DoCtx.
Proof. reflexivity. Qed.
Lemma trF_TryWithCtx e2 e3 :
  translateF (F.TryWithCtx e2 e3) = P.TryWithCtx (translate e2) (translate e3).
Proof. reflexivity. Qed.
Lemma trF_UnOpCtx op : translateF (F.UnOpCtx op) = P.UnOpCtx (tr_un_op op).
Proof. reflexivity. Qed.
Lemma trF_BinOpLCtx op v : translateF (F.BinOpLCtx op v) = P.BinOpLCtx (tr_bin_op op) (translateV v).
Proof. reflexivity. Qed.
Lemma trF_BinOpRCtx op e : translateF (F.BinOpRCtx op e) = P.BinOpRCtx (tr_bin_op op) (translate e).
Proof. reflexivity. Qed.
Lemma trF_IfCtx e1 e2 : translateF (F.IfCtx e1 e2) = P.IfCtx (translate e1) (translate e2).
Proof. reflexivity. Qed.
Lemma trF_PairLCtx v : translateF (F.PairLCtx v) = P.PairLCtx (translateV v).
Proof. reflexivity. Qed.
Lemma trF_PairRCtx e : translateF (F.PairRCtx e) = P.PairRCtx (translate e).
Proof. reflexivity. Qed.
Lemma trF_FstCtx : translateF F.FstCtx = P.FstCtx.
Proof. reflexivity. Qed.
Lemma trF_SndCtx : translateF F.SndCtx = P.SndCtx.
Proof. reflexivity. Qed.
Lemma trF_InjLCtx : translateF F.InjLCtx = P.InjLCtx.
Proof. reflexivity. Qed.
Lemma trF_InjRCtx : translateF F.InjRCtx = P.InjRCtx.
Proof. reflexivity. Qed.
Lemma trF_CaseCtx e1 e2 : translateF (F.CaseCtx e1 e2) = P.CaseCtx (translate e1) (translate e2).
Proof. reflexivity. Qed.
Lemma trF_ObserveCtx : translateF F.ObserveCtx = P.DoCtx.
Proof. reflexivity. Qed.

(* Evaluation contexts. *)
Lemma trK_nil : translateK [] = [].
Proof. reflexivity. Qed.
Lemma trK_cons f k : translateK (f :: k) = translateF f :: translateK k.
Proof. reflexivity. Qed.

Create HintDb tr.
#[export] Hint Rewrite tr_Val tr_Do tr_Eff tr_TryWith tr_Var tr_Rec tr_App tr_UnOp
  tr_BinOp tr_If tr_Pair tr_Fst tr_Snd tr_InjL tr_InjR tr_Case tr_Pick tr_Observe
  trV_LitV trV_RecV trV_PairV trV_InjLV trV_InjRV trV_ContV
  trF_AppLCtx trF_AppRCtx trF_DoCtx trF_TryWithCtx trF_UnOpCtx trF_BinOpLCtx
  trF_BinOpRCtx trF_IfCtx trF_PairLCtx trF_PairRCtx trF_FstCtx trF_SndCtx
  trF_InjLCtx trF_InjRCtx trF_CaseCtx trF_ObserveCtx trK_nil trK_cons : tr.

(* ========================================================================== *)
(** * [wf] computation rules (rewrite DB [wf]). *)

Lemma wf_Val v : wf (F.Val v) = wfV v.
Proof. reflexivity. Qed.
Lemma wf_Do e : wf (F.Do e) = wf e.
Proof. reflexivity. Qed.
Lemma wf_Eff v k : wf (F.Eff v k) = (wfV v ∧ wfK k).
Proof. reflexivity. Qed.
Lemma wf_TryWith e1 e2 e3 : wf (F.TryWith e1 e2 e3) = (wf e1 ∧ wf e2 ∧ wf e3).
Proof. reflexivity. Qed.
Lemma wf_Var x : wf (F.Var x) = True.
Proof. reflexivity. Qed.
Lemma wf_Rec f x e : wf (F.Rec f x e) = wf e.
Proof. reflexivity. Qed.
Lemma wf_App e1 e2 : wf (F.App e1 e2) = (wf e1 ∧ wf e2).
Proof. reflexivity. Qed.
Lemma wf_UnOp op e : wf (F.UnOp op e) = wf e.
Proof. reflexivity. Qed.
Lemma wf_BinOp op e1 e2 : wf (F.BinOp op e1 e2) = (wf e1 ∧ wf e2).
Proof. reflexivity. Qed.
Lemma wf_If e0 e1 e2 : wf (F.If e0 e1 e2) = (wf e0 ∧ wf e1 ∧ wf e2).
Proof. reflexivity. Qed.
Lemma wf_Pair e1 e2 : wf (F.Pair e1 e2) = (wf e1 ∧ wf e2).
Proof. reflexivity. Qed.
Lemma wf_Fst e : wf (F.Fst e) = wf e.
Proof. reflexivity. Qed.
Lemma wf_Snd e : wf (F.Snd e) = wf e.
Proof. reflexivity. Qed.
Lemma wf_InjL e : wf (F.InjL e) = wf e.
Proof. reflexivity. Qed.
Lemma wf_InjR e : wf (F.InjR e) = wf e.
Proof. reflexivity. Qed.
Lemma wf_Case e0 e1 e2 : wf (F.Case e0 e1 e2) = (wf e0 ∧ wf e1 ∧ wf e2).
Proof. reflexivity. Qed.
Lemma wf_Pick : wf F.Pick = False.
Proof. reflexivity. Qed.
Lemma wf_Observe e : wf (F.Observe e) = False.
Proof. reflexivity. Qed.

Lemma wfV_LitV l : wfV (F.LitV l) = True.
Proof. reflexivity. Qed.
Lemma wfV_RecV f x e : wfV (F.RecV f x e) = wf e.
Proof. reflexivity. Qed.
Lemma wfV_PairV v1 v2 : wfV (F.PairV v1 v2) = (wfV v1 ∧ wfV v2).
Proof. reflexivity. Qed.
Lemma wfV_InjLV v : wfV (F.InjLV v) = wfV v.
Proof. reflexivity. Qed.
Lemma wfV_InjRV v : wfV (F.InjRV v) = wfV v.
Proof. reflexivity. Qed.
Lemma wfV_ContV k : wfV (F.ContV k) = wfK k.
Proof. reflexivity. Qed.

Lemma wfF_AppLCtx v : wfF (F.AppLCtx v) = wfV v.
Proof. reflexivity. Qed.
Lemma wfF_AppRCtx e : wfF (F.AppRCtx e) = wf e.
Proof. reflexivity. Qed.
Lemma wfF_DoCtx : wfF F.DoCtx = True.
Proof. reflexivity. Qed.
Lemma wfF_TryWithCtx e2 e3 : wfF (F.TryWithCtx e2 e3) = (wf e2 ∧ wf e3).
Proof. reflexivity. Qed.
Lemma wfF_UnOpCtx op : wfF (F.UnOpCtx op) = True.
Proof. reflexivity. Qed.
Lemma wfF_BinOpLCtx op v : wfF (F.BinOpLCtx op v) = wfV v.
Proof. reflexivity. Qed.
Lemma wfF_BinOpRCtx op e : wfF (F.BinOpRCtx op e) = wf e.
Proof. reflexivity. Qed.
Lemma wfF_IfCtx e1 e2 : wfF (F.IfCtx e1 e2) = (wf e1 ∧ wf e2).
Proof. reflexivity. Qed.
Lemma wfF_PairLCtx v : wfF (F.PairLCtx v) = wfV v.
Proof. reflexivity. Qed.
Lemma wfF_PairRCtx e : wfF (F.PairRCtx e) = wf e.
Proof. reflexivity. Qed.
Lemma wfF_FstCtx : wfF F.FstCtx = True.
Proof. reflexivity. Qed.
Lemma wfF_SndCtx : wfF F.SndCtx = True.
Proof. reflexivity. Qed.
Lemma wfF_InjLCtx : wfF F.InjLCtx = True.
Proof. reflexivity. Qed.
Lemma wfF_InjRCtx : wfF F.InjRCtx = True.
Proof. reflexivity. Qed.
Lemma wfF_CaseCtx e1 e2 : wfF (F.CaseCtx e1 e2) = (wf e1 ∧ wf e2).
Proof. reflexivity. Qed.
Lemma wfF_ObserveCtx : wfF F.ObserveCtx = False.
Proof. reflexivity. Qed.

Lemma wfK_nil : wfK [] = True.
Proof. reflexivity. Qed.
Lemma wfK_cons f k : wfK (f :: k) = (wfF f ∧ wfK k).
Proof. reflexivity. Qed.

Create HintDb wf.
#[export] Hint Rewrite wf_Val wf_Do wf_Eff wf_TryWith wf_Var wf_Rec wf_App wf_UnOp
  wf_BinOp wf_If wf_Pair wf_Fst wf_Snd wf_InjL wf_InjR wf_Case wf_Pick wf_Observe
  wfV_LitV wfV_RecV wfV_PairV wfV_InjLV wfV_InjRV wfV_ContV
  wfF_AppLCtx wfF_AppRCtx wfF_DoCtx wfF_TryWithCtx wfF_UnOpCtx wfF_BinOpLCtx
  wfF_BinOpRCtx wfF_IfCtx wfF_PairLCtx wfF_PairRCtx wfF_FstCtx wfF_SndCtx
  wfF_InjLCtx wfF_InjRCtx wfF_CaseCtx wfF_ObserveCtx wfK_nil wfK_cons : wf.

(* ========================================================================== *)
(** * Inversions. *)

Lemma val_translate_inv e w :
  translate e = P.Val w → wf e → ∃ v, e = F.Val v ∧ w = translateV v.
Proof.
  destruct e; autorewrite with tr; intros Heq Hwf;
    autorewrite with wf in Hwf; try (destruct Hwf; fail);
    simplify_eq; eauto.
Qed.

Lemma eff_translate_inv e w k :
  translate e = P.Eff w k → wf e →
  ∃ v k0, e = F.Eff v k0 ∧ w = translateV v ∧ k = translateK k0.
Proof.
  destruct e; autorewrite with tr; intros Heq Hwf;
    autorewrite with wf in Hwf; try (destruct Hwf; fail);
    simplify_eq; eauto.
Qed.

(* ========================================================================== *)
(** * Injectivity of the base-type conversions and of [translateV] on [wf]. *)

Lemma tr_base_lit_inj : Inj (=) (=) tr_base_lit.
Proof. intros l1 l2; destruct l1, l2; cbn; congruence. Qed.
Lemma tr_un_op_inj : Inj (=) (=) tr_un_op.
Proof. intros o1 o2; destruct o1, o2; cbn; congruence. Qed.
Lemma tr_bin_op_inj : Inj (=) (=) tr_bin_op.
Proof. intros o1 o2; destruct o1, o2; cbn; congruence. Qed.

Local Ltac inj_solve :=
  intros;
  match goal with |- ?l = ?r => is_var r; destruct r end;
  autorewrite with tr wf in *;
  try match goal with H : False |- _ => destruct H end;
  destruct_and?;
  simplify_eq;
  repeat match goal with
  | H : tr_base_lit ?a = tr_base_lit ?b |- _ => apply tr_base_lit_inj in H
  | H : tr_un_op ?a = tr_un_op ?b |- _ => apply tr_un_op_inj in H
  | H : tr_bin_op ?a = tr_bin_op ?b |- _ => apply tr_bin_op_inj in H
  end; simplify_eq;
  try (f_equal; eauto).

Lemma translateV_inj v1 :
  wfV v1 → ∀ v2, wfV v2 → translateV v1 = translateV v2 → v1 = v2.
Proof.
  apply (F.val_ind'
    (λ e1, wf e1 → ∀ e2, wf e2 → translate e1 = translate e2 → e1 = e2)
    (λ v1, wfV v1 → ∀ v2, wfV v2 → translateV v1 = translateV v2 → v1 = v2)
    (λ f1, wfF f1 → ∀ f2, wfF f2 → translateF f1 = translateF f2 → f1 = f2)
    (λ k1, wfK k1 → ∀ k2, wfK k2 → translateK k1 = translateK k2 → k1 = k2)).
  all: inj_solve.
Qed.

(* ========================================================================== *)
(** * Operator-evaluation commutation. *)

Lemma translate_un_op op v v' :
  FS.un_op_eval op v = Some v' →
  PS.un_op_eval (tr_un_op op) (translateV v) = Some (translateV v').
Proof.
  destruct op, v as [l| | | | |]; try (destruct l); cbn;
    intro Heq; simplify_eq; reflexivity.
Qed.

Lemma translate_bin_op op v1 v2 v' :
  wfV v1 → wfV v2 →
  FS.bin_op_eval op v1 v2 = Some v' →
  PS.bin_op_eval (tr_bin_op op) (translateV v1) (translateV v2) = Some (translateV v').
Proof.
  intros Hwf1 Hwf2. rewrite /FS.bin_op_eval /PS.bin_op_eval.
  case_decide as Hop; case_decide as Hop'.
  - intros Heq; simplify_eq.
    autorewrite with tr; cbn [tr_base_lit]. do 3 f_equal.
    case_bool_decide as H1; case_bool_decide as H2; try done.
    + exfalso; apply H2; by apply translateV_inj.
    + exfalso; apply H1; by f_equal.
  - exfalso; apply Hop'; rewrite Hop //.
  - exfalso; apply Hop, tr_bin_op_inj; by rewrite Hop'.
  - destruct v1 as [l1| | | | |], v2 as [l2| | | | |];
      try (destruct l1); try (destruct l2);
      destruct op; cbn in *; intros Heq; simplify_eq; try reflexivity; congruence.
Qed.

(* ========================================================================== *)
(** * [wf] inherited by the focus of an evaluation context. *)

Lemma wf_fill_frame_inv f e : wf (FS.fill_frame f e) → wf e ∧ wfF f.
Proof. destruct f; cbn [FS.fill_frame]; autorewrite with wf; tauto. Qed.

Lemma wf_fill_inv k e : wf (FS.fill k e) → wf e ∧ wfK k.
Proof.
  induction k as [|f k IH]; cbn [FS.fill]; first (autorewrite with wf; tauto).
  intros H. apply wf_fill_frame_inv in H as [H1 H2].
  apply IH in H1 as [H3 H4]. autorewrite with wf. tauto.
Qed.

(* ========================================================================== *)
(** * Pure-step simulation (shared fragment). *)

(* Every well-formed Ficus head step is matched by a PureFicus head step on the
   translation. The primitive [Pick]/[Observe] head rules are excluded because
   [wf] of such a redex is [False]; [ObserveS] is excluded by the empty
   observation. *)
Lemma translate_head_step e e' :
  wf e → FS.head_step e [] e' → PS.head_step (translate e) (translate e').
Proof.
  intros Hwf Hstep.
  inversion Hstep; subst; autorewrite with tr in *; cbn [tr_base_lit] in *;
    autorewrite with wf in Hwf; try (destruct Hwf; fail).
  all: try (econstructor; eauto; fail).
  - (* BetaS *) apply PS.BetaS. rewrite !translate_subst'. by autorewrite with tr.
  - (* ContS *) apply PS.ContS. rewrite translate_fill. by autorewrite with tr.
  - (* UnOpS *) apply PS.UnOpS. by apply translate_un_op.
  - (* BinOpS *) destruct Hwf as [Hv1 Hv2].
    apply PS.BinOpS. by apply translate_bin_op.
Qed.

Lemma translate_prim_step k r r' :
  wf (FS.fill k r) → FS.head_step r [] r' →
  PS.prim_step (translate (FS.fill k r)) (translate (FS.fill k r')).
Proof.
  intros Hwf Hstep.
  rewrite !translate_fill.
  apply (PS.Ectx_prim_step _ _ (translateK k) (translate r) (translate r')); [done..|].
  apply wf_fill_inv in Hwf as [Hr _].
  by apply translate_head_step.
Qed.

(* ========================================================================== *)
(** * Value reflection. *)

Lemma val_reflect e w :
  P.to_val (translate e) = Some w → wf e → ∃ v, e = F.Val v ∧ w = translateV v.
Proof.
  intros H%P.of_to_val. symmetry in H. by apply val_translate_inv.
Qed.
