(* predet/handlers_p.v — PureFicus side of [handlers.v]. *)
(* This file is part of Ficus.

   Copyright (C) 2026 Zichen Zhang, Simon Oddershede Gregersen,
   and Joseph Tassarotti
   SPDX-License-Identifier: BSD-3-Clause OR LGPL-3.0-or-later *)

(* Reduction stepper + the PureFicus run-handler initialization. Kept in a
   separate file so it can [Import] the PureFicus language unqualified without
   clashing with the Ficus imports of [handlers.v]. Depends only on [defs]. *)

From stdpp Require Import binders strings.
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import language.
From pureficus.language Require Import syntax semantics neutral_contexts iris_language notation.
From pureficus.language.lib Require Import trivial.
From pureficus.language.effects Require nondet primproph.
From pureficus.program_logic Require Import tactics deep_handler_reasoning.
From case_studies.predet Require Import defs.

(* ----- PureFicus reduction stepper (over [rtc prim_step]; deterministic). ----- *)

Lemma P_bubble_eff (K : ectx) (v : val) `{!NeutralEctx K} :
  rtc prim_step (fill K (Eff v [])) (Eff v K).
Proof. rewrite -{2}(app_nil_r K). by apply rtc_prim_step_Eff. Qed.

Ltac split_neutral K cont :=
  lazymatch K with
  | [] => cont (@nil frame) (@nil frame)
  | ?f :: ?K' =>
    split_neutral K' ltac:(fun Kp Kn =>
      lazymatch Kp with
      | [] =>
        tryif (let _ := constr:(_ : NeutralFrame f) in idtac)
        then cont (@nil frame) (f :: Kn)
        else cont (f :: @nil frame) Kn
      | _ => cont (f :: Kp) Kn
      end)
  end.

(* EqOp tag dispatch for PureFicus. *)
Lemma prim_step_EqOp_same (z : Z) :
  prim_step (BinOp EqOp #z #z) (Val (LitV (LitBool true))).
Proof.
  apply prim_step_BinOp. rewrite /bin_op_eval.
  destruct (decide (EqOp = EqOp)) as [_|?]; [|done].
  by rewrite bool_decide_eq_true_2.
Qed.
Lemma prim_step_EqOp_diff (z1 z2 : Z) :
  z1 ≠ z2 → prim_step (BinOp EqOp #z1 #z2) (Val (LitV (LitBool false))).
Proof.
  intros Hne. apply prim_step_BinOp. rewrite /bin_op_eval.
  destruct (decide (EqOp = EqOp)) as [_|?]; [|done].
  do 3 f_equal. apply bool_decide_eq_false_2. intros Heq. apply Hne. congruence.
Qed.
Lemma prim_step_EqOp_neq (v1 v2 : val) :
  v1 ≠ v2 → prim_step (BinOp EqOp (Val v1) (Val v2)) (Val (LitV (LitBool false))).
Proof.
  intros Hne. apply prim_step_BinOp. rewrite /bin_op_eval.
  destruct (decide (EqOp = EqOp)) as [_|?]; [|done].
  by rewrite bool_decide_eq_false_2.
Qed.

(* reshape that also descends into [TryWith] scrutinees and [Label]. *)
Ltac pfreshape e tac :=
  let reverse_ctx k :=
    let rec go acc k :=
      match k with [] => acc | ?f :: ?k => go (f :: acc) k end
    in go (@nil frame) k
  in
  let rec go k e :=
    match e with
    | Do ?e                 => add_item DoCtx k e
    | App ?e (Val ?v)       => add_item (AppLCtx v) k e
    | App ?e1 ?e2           => add_item (AppRCtx e1) k e2
    | UnOp ?op ?e           => add_item (UnOpCtx op) k e
    | BinOp ?op ?e (Val ?v) => add_item (BinOpLCtx op v) k e
    | BinOp ?op ?e1 ?e2     => add_item (BinOpRCtx op e1) k e2
    | If ?e0 ?e1 ?e2        => add_item (IfCtx e1 e2) k e0
    | Pair ?e (Val ?v)      => add_item (PairLCtx v) k e
    | Pair ?e1 ?e2          => add_item (PairRCtx e1) k e2
    | Fst ?e                => add_item FstCtx k e
    | Snd ?e                => add_item SndCtx k e
    | InjL ?e               => add_item InjLCtx k e
    | InjR ?e               => add_item InjRCtx k e
    | Case ?e0 ?e1 ?e2      => add_item (CaseCtx e1 e2) k e0
    | Label ?e              => add_item LabelCtx k e
    | TryWith ?e1 ?e2 ?e3   => add_item (TryWithCtx e2 e3) k e1
    | _                     => let k := reverse_ctx k in tac k e
    end
  with add_item f k e := go (f :: k) e || (let k := reverse_ctx k in tac k e)
  in go (@nil frame) e.

Ltac Pstep :=
  match goal with
  | |- rtc prim_step ?e _ =>
    pfreshape e ltac:(fun k e' =>
      lazymatch e' with
      | Eff _ _ =>
        split_neutral k ltac:(fun Kp Kn =>
          lazymatch Kn with
          | [] => fail
          | _ => etrans;
                 [ apply (rtc_prim_step_fill Kp); apply (rtc_prim_step_Eff (k := Kn))
                 | cbn [fill fill_frame app] ]
          end)
      | _ =>
        eapply rtc_l;
        [ apply (prim_step_fill k);
          lazymatch e' with
          | App (Val (RecV _ _ _)) (Val _) => apply prim_step_beta
          | App (Val (ContV _)) (Val _)     => apply prim_step_Cont
          | Rec _ _ _                       => apply prim_step_Rec
          | Fst (Val (PairV _ _))           => apply prim_step_Fst
          | Snd (Val (PairV _ _))           => apply prim_step_Snd
          | Pair (Val _) (Val _)            => apply prim_step_Pair
          | InjL (Val _)                    => apply prim_step_InjL
          | InjR (Val _)                    => apply prim_step_InjR
          | Case (Val (InjLV _)) _ _        => apply prim_step_Case_InjL
          | Case (Val (InjRV _)) _ _        => apply prim_step_Case_InjR
          | If (Val (LitV (LitBool true))) _ _  => apply prim_step_If_true
          | If (Val (LitV (LitBool false))) _ _ => apply prim_step_If_false
          | Do (Val _)                      => apply prim_step_Do
          | Label (Val (LitV (LitInt _)))   => apply prim_step_Label
          | BinOp EqOp (Val (LitV (LitInt ?z))) (Val (LitV (LitInt ?z))) =>
              apply prim_step_EqOp_same
          | BinOp EqOp (Val (LitV (LitInt _))) (Val (LitV (LitInt _))) =>
              apply prim_step_EqOp_diff; intros Hc; vm_compute in Hc; discriminate
          | TryWith (Val _) _ _             => apply prim_step_TryWithVal
          | TryWith (Eff _ _) _ _           => apply prim_step_TryWithEff
          end
        | ]; simpl
      end)
  end.
Ltac Psteps := repeat Pstep.

(* The fixed residual handlers of the PureFicus run-handler stack. As on the
   Ficus side, recursive values that get substituted ([GO_P] = the 3-arg shallow
   handler with an entropy argument; [deep_try_with]; [Hobs_clause_P]/[Robs_P])
   are [val]s; the [TryWith] handler/return clauses are [expr]s. The shallow
   pick-handler clause [Hpick_P ent] is parameterized by the entropy value [ent]
   (= [encode_entropy b]). *)
Definition GO_P : val :=
  (rec: "go" "k" "r" "entropy" :=
     TryWith ("k" "r")
       (λ: "args" "k",
          let: "eff" := Fst "args" in
          let: "val" := Snd "args" in
          if: "eff" = #nondet.EFF_PICK then
            match: "entropy" with
              SOME "x" => let: "hd" := Fst "x" in let: "tl" := Snd "x" in "go" "k" "hd" "tl"
            | NONE => diverge #()
            end
          else "go" "k" (do: "args") "entropy")
       (λ: "res", "res"))%V.

Definition Hobs_clause_P : val :=
  (λ: "args" "k",
     let: "eff" := Fst "args" in
     let: "val" := Snd "args" in
     if: "eff" = #primproph.EFF_OBSERVE
     then (Label #primproph.EFF_OBSERVE, "val");; "k" #()
     else "k" (do: "args"))%V.

Definition Robs_P : val := (λ: "res", "res")%V.

Definition Hpick_P (ent : val) : expr :=
  (λ: "args" "k",
     let: "eff" := Fst "args" in
     let: "val" := Snd "args" in
     if: "eff" = #nondet.EFF_PICK then
       match: ent with
         SOME "x" => let: "hd" := Fst "x" in let: "tl" := Snd "x" in GO_P "k" "hd" "tl"
       | NONE => diverge #()
       end
     else GO_P "k" (do: "args") ent).
Definition Rpick_P : expr := (λ: "res", "res").

Definition Hobs_P : expr :=
  (λ: "v" "k", Hobs_clause_P "v" (λ: "w", deep_try_with (λ: <>, "k" "w") Hobs_clause_P Robs_P)).

(* The PureFicus running handler stack, parameterized by the remaining entropy [b]. *)
Definition HStack_P (b : list bool) (e : P.expr) : P.expr :=
  TryWith (TryWith e (Hpick_P (PNR.encode_entropy b)) Rpick_P) Hobs_P Robs_P.

(* Initialization (analogue of [Hctx_F_init]). *)
Lemma Hctx_P_init (b : list bool) (e : P.expr) :
  rtc prim_step (Hctx_P b e) (HStack_P b e).
Proof.
  rewrite /Hctx_P /PPR.primproph_run /PNR.nondet_run
          /pureficus.language.effects.impl.nondet_run.go /deep_try_with.
  Psteps.
  match goal with |- rtc _ ?x ?y => assert (x = y) as -> by reflexivity end.
  apply rtc_refl.
Qed.

(* Pick-resolution: the shallow handler consumes the entropy head [a] and
   reinstalls itself with the remaining entropy [b'] around the resumption.
   PureFicus is deterministic, so the whole reduction is plain [prim_step]. *)
Lemma pick_resolve_P (a : bool) (b' : list bool) (k0 : ectx) (w2 : val) :
  rtc prim_step (HStack_P (a :: b') (Eff (PairV #nondet.EFF_PICK w2) k0))
                (HStack_P b' (fill k0 (Val #a))).
Proof.
  unfold HStack_P, Hpick_P. cbn [PNR.encode_entropy]. unfold GO_P. Psteps.
  match goal with |- rtc _ ?x ?y => assert (x = y) as -> by reflexivity end.
  apply rtc_refl.
Qed.

(* Observe-resolution: the [EFF_OBSERVE] effect is forwarded by the shallow
   handler to the deep handler, which emits a [Label] (recording nothing
   observable to [adequate NotStuck]) and reinstalls itself; the continuation
   re-enters the shallow handler with the entropy [b] unchanged. *)
Lemma observe_resolve_P (v : val) (b : list bool) (k0 : ectx) :
  rtc prim_step (HStack_P b (Eff (PairV #primproph.EFF_OBSERVE v) k0))
                (HStack_P b (fill k0 (Val #()))).
Proof.
  unfold HStack_P, Hpick_P, Hobs_P, Hobs_clause_P. unfold GO_P, deep_try_with. Psteps.
  match goal with |- rtc _ ?x ?y => assert (x = y) as -> by reflexivity end.
  apply rtc_refl.
Qed.

(* Termination: both run-handlers return a value unchanged. *)
Lemma return_P (b : list bool) (v : val) :
  rtc prim_step (HStack_P b (Val v)) (Val v).
Proof.
  unfold HStack_P, Rpick_P, Robs_P. Psteps. apply rtc_refl.
Qed.

(* If the running stack is reducible, the user-core can progress (step / value /
   effect). Used to reflect not_stuck across the translation. *)
Lemma reducible_HStack_P_inv (b : list bool) (e_P : P.expr) :
  reducible (HStack_P b e_P) () →
  (∃ e_P', prim_step e_P e_P') ∨ (∃ v, e_P = Val v) ∨ (∃ w k, e_P = Eff w k).
Proof.
  intros Hred.
  destruct (to_val e_P) as [v|] eqn:Hv.
  { right; left. exists v. symmetry. exact (of_to_val _ _ Hv). }
  destruct (to_eff e_P) as [[w k]|] eqn:He.
  { right; right. exists w, k. symmetry. exact (of_to_eff _ _ _ He). }
  left.
  assert (reducible e_P ()) as Hre.
  { unfold HStack_P in Hred.
    apply (reducible_fill_frame_inv (TryWithCtx (Hpick_P (PNR.encode_entropy b)) Rpick_P) e_P Hv He).
    apply (reducible_fill_frame_inv (TryWithCtx Hobs_P (Val Robs_P))
             (TryWith e_P (Hpick_P (PNR.encode_entropy b)) Rpick_P) eq_refl eq_refl).
    exact Hred. }
  destruct Hre as (κ & e' & σ' & efs & Hps). destruct efs; [|done].
  exists e'. exact Hps.
Qed.

(* A non-PICK / non-OBSERVE effect raised by the user core is forwarded out of
   both run-handlers (the effect is the argument of each [go]/[k] application, so
   it bubbles out before the application betas) and escapes to the top as a stuck
   [Eff]. Hence PureFicus gets stuck on such [e], contradicting the model
   soundness hypothesis. The two effect-tag disequality checks are discharged
   from the abstract hypotheses [tag ≠ EFF_PICK], [tag ≠ EFF_OBSERVE]. *)
Ltac Pstep_neq :=
  match goal with
  | |- rtc prim_step ?e _ =>
    pfreshape e ltac:(fun k e' =>
      lazymatch e' with
      | BinOp EqOp (Val _) (Val _) =>
        eapply rtc_l;
        [ apply (prim_step_fill k); apply prim_step_EqOp_neq; assumption | ]; simpl
      end)
  end.

Lemma forward_phase_P (b : list bool) (w1 w2 : val) (k0 : ectx) :
  w1 ≠ #nondet.EFF_PICK → w1 ≠ #primproph.EFF_OBSERVE →
  ∃ K, rtc prim_step (HStack_P b (Eff (PairV w1 w2) k0)) (Eff (PairV w1 w2) K).
Proof.
  intros Hp Ho. eexists.
  unfold HStack_P, Hpick_P, Hobs_P, Hobs_clause_P.
  Psteps. Pstep_neq. Psteps. Pstep_neq. Psteps. apply rtc_refl.
Qed.

(* A non-pair effect payload gets stuck at the handler's [Fst] projection, so
   PureFicus is again stuck (and the soundness hypothesis is contradicted). *)
Lemma nonpair_stuck_P (b : list bool) (w : val) (k0 : ectx) :
  (∀ v1 v2, w ≠ PairV v1 v2) →
  ∃ P', rtc prim_step (HStack_P b (Eff w k0)) P'
        ∧ to_val P' = None ∧ irreducible P' ().
Proof.
  intros Hnp. eexists. split; [|split].
  - unfold HStack_P, Hpick_P. Psteps. apply rtc_refl.
  - reflexivity.
  - (* the residual is [TryWith (App _ (Fst w)) Hobs_P Robs_P], stuck at [Fst w] *)
    apply not_reducible. intros Hred.
    apply (reducible_fill_frame_inv (TryWithCtx Hobs_P (Val Robs_P))) in Hred; [|done|done].
    apply (reducible_fill_frame_inv (AppRCtx (Lam (BNamed "eff") _))) in Hred; [|done|done].
    destruct Hred as (κ & e' & σ' & efs & Hps). destruct efs; [|done].
    inversion Hps as [k r r' Heq Heq' Hhead]. destruct k as [|f k]; cbn [fill] in Heq.
    + subst r. inversion Hhead; subst. by eapply Hnp.
    + destruct f; cbn [fill_frame] in Heq; try discriminate.
      injection Heq as Heq. destruct k as [|f' k']; cbn [fill] in Heq.
      * subst r. by inversion Hhead.
      * destruct f'; cbn [fill_frame] in Heq; discriminate.
Qed.
