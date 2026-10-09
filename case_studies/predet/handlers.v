(* predet/handlers.v — operational reductions of the run-handlers. *)
(* This file is part of Ficus.

   Copyright (C) 2026 Zichen Zhang, Simon Oddershede Gregersen,
   and Joseph Tassarotti
   SPDX-License-Identifier: BSD-3-Clause OR LGPL-3.0-or-later *)

(* Reduction steppers + initialization, resolution, and inversion lemmas. *)


From stdpp Require Import binders strings.
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import language.
From ficus.language Require Import syntax semantics neutral_contexts iris_language notation.
From ficus.program_logic Require Import tactics deep_handler_reasoning.
From case_studies.predet Require Import defs simulation.

(* ----- Ficus reduction stepper (over [rtc pure_prim_step]). ----- *)

Lemma F_bubble_eff (K : ectx) (v : val) `{!NeutralEctx K} :
  rtc pure_prim_step (fill K (Eff v [])) (Eff v K).
Proof. rewrite -{2}(app_nil_r K). by apply rtc_pure_prim_step_Eff. Qed.

(* Split a context [K] (outermost-first) as [Kp ++ Kn] with [Kn] the maximal
   neutral suffix (the innermost frames), invoking [cont Kp Kn]. *)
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

(* Like [reshape_expr_least] but also descends into the scrutinee of [TryWith]
   (so handler stacks are reduced); stops at variables / values. *)
Ltac freshape e tac :=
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
    | Observe (Val ?w)      => let k := reverse_ctx k in tac k (Observe (Val w))
    | Observe ?e            => add_item ObserveCtx k e
    | TryWith ?e1 ?e2 ?e3   => add_item (TryWithCtx e2 e3) k e1
    | _                     => let k := reverse_ctx k in tac k e
    end
  with add_item f k e := go (f :: k) e || (let k := reverse_ctx k in tac k e)
  in go (@nil frame) e.

(* Eff-tag dispatch: [BinOp EqOp #z #z] / [BinOp EqOp #z1 #z2] with z1≠z2. *)
Lemma pure_prim_step_EqOp_same (z : Z) :
  pure_prim_step (BinOp EqOp #z #z) (Val (LitV (LitBool true))).
Proof.
  apply pure_prim_step_BinOp. rewrite /bin_op_eval.
  destruct (decide (EqOp = EqOp)) as [_|?]; [|done].
  by rewrite bool_decide_eq_true_2.
Qed.
Lemma pure_prim_step_EqOp_diff (z1 z2 : Z) :
  z1 ≠ z2 → pure_prim_step (BinOp EqOp #z1 #z2) (Val (LitV (LitBool false))).
Proof.
  intros Hne. apply pure_prim_step_BinOp. rewrite /bin_op_eval.
  destruct (decide (EqOp = EqOp)) as [_|?]; [|done].
  do 3 f_equal. apply bool_decide_eq_false_2. intros Heq. apply Hne. congruence.
Qed.

Ltac Fstep :=
  match goal with
  | |- rtc pure_prim_step ?e _ =>
    freshape e ltac:(fun k e' =>
      lazymatch e' with
      | Eff _ _ =>
        split_neutral k ltac:(fun Kp Kn =>
          lazymatch Kn with
          | [] => fail
          | _ => etrans;
                 [ apply (rtc_pure_prim_step_fill Kp);
                   apply (rtc_pure_prim_step_Eff (k := Kn))
                 | cbn [fill fill_frame app] ]
          end)
      | _ =>
        eapply rtc_l;
        [ apply (pure_prim_step_fill k);
          lazymatch e' with
          | App (Val (RecV _ _ _)) (Val _) => apply pure_prim_step_beta
          | App (Val (ContV _)) (Val _)     => apply pure_prim_step_Cont
          | Rec _ _ _                       => apply pure_prim_step_Rec
          | Fst (Val (PairV _ _))           => apply pure_prim_step_Fst
          | Snd (Val (PairV _ _))           => apply pure_prim_step_Snd
          | Pair (Val _) (Val _)            => apply pure_prim_step_Pair
          | InjL (Val _)                    => apply pure_prim_step_InjL
          | InjR (Val _)                    => apply pure_prim_step_InjR
          | Case (Val (InjLV _)) _ _        => apply pure_prim_step_Case_InjL
          | Case (Val (InjRV _)) _ _        => apply pure_prim_step_Case_InjR
          | If (Val (LitV (LitBool true))) _ _  => apply pure_prim_step_If_true
          | If (Val (LitV (LitBool false))) _ _ => apply pure_prim_step_If_false
          | Do (Val _)                      => apply pure_prim_step_Do
          | BinOp EqOp (Val (LitV (LitInt ?z))) (Val (LitV (LitInt ?z))) =>
              apply pure_prim_step_EqOp_same
          | BinOp EqOp (Val (LitV (LitInt _))) (Val (LitV (LitInt _))) =>
              apply pure_prim_step_EqOp_diff; intros Hc; vm_compute in Hc; discriminate
          | TryWith (Val _) _ _             => apply pure_prim_step_TryWithVal
          | TryWith (Eff _ _) _ _           => apply pure_prim_step_TryWithEff
          end
        | ]; simpl
      end)
  end.
Ltac Fsteps := repeat Fstep.

Lemma pure_prim_step_prim_step e e' : pure_prim_step e e' → prim_step e [] e'.
Proof. apply pure_prim_step_safe. Qed.

(* ----- Lifting pure steps and primitive head-steps to [rtc] over the
   observation-erased step relation [Fstep_rel]. ----- *)
Definition Fstep_rel (e e' : expr) : Prop := ∃ κs, prim_step e κs e'.

Lemma pure_Fstep e e' : pure_prim_step e e' → Fstep_rel e e'.
Proof. exists []. by apply pure_prim_step_prim_step. Qed.

Lemma rtc_pure_Fstep e e' : rtc pure_prim_step e e' → rtc Fstep_rel e e'.
Proof. induction 1; [done | by econstructor; [apply pure_Fstep|]]. Qed.

(* The fixed residual handlers of the run-handler stack (see the init residual).
   The recursive values that get *substituted* during the handler beta-reductions
   ([GO] = [nondet_run]'s shallow handler value; [deep_try_with] = the deep
   handler value; [Hobs_clause]/[Robs] = the observe clause/return passed by
   value) are [val]s. The [TryWith] handler/return *clauses* themselves are
   [expr]s ([Rec]), because [TryWith] does not evaluate them. *)
Definition GO : val :=
  (rec: "go" "k" "r" :=
     TryWith ("k" "r")
       (λ: "args" "k",
          let: "eff" := Fst "args" in
          if: "eff" = #nondet.EFF_PICK then "go" "k" Pick else "go" "k" (do: "args"))
       (λ: "res", "res"))%V.

Definition Hobs_clause : val :=
  (λ: "args" "k",
     let: "eff" := Fst "args" in
     if: "eff" = #primproph.EFF_OBSERVE
     then (let: "v" := Snd "args" in Observe "v";; "k" #())
     else "k" (do: "args"))%V.

Definition Robs : val := (λ: "res", "res")%V.

(* Shallow pick-handler clauses (exprs). *)
Definition Hpick : expr :=
  (λ: "args" "k",
     let: "eff" := Fst "args" in
     if: "eff" = #nondet.EFF_PICK then GO "k" Pick else GO "k" (do: "args")).
Definition Rpick : expr := (λ: "res", "res").

(* Deep observe-handler clause (expr): the [deep_try_with] self-reinstall wrapper. *)
Definition Hobs : expr :=
  (λ: "v" "k", Hobs_clause "v" (λ: "w", deep_try_with (λ: <>, "k" "w") Hobs_clause Robs)).

(* The running handler stack: deep observe-handler around shallow pick-handler
   around the user program [e]. *)
Definition HStack_F (e : F.expr) : F.expr :=
  TryWith (TryWith e Hpick Rpick) Hobs Robs.

(* Initialization: [Hctx_F e] reduces to the running handler stack [HStack_F e]
   (deep observe-handler around shallow pick-handler around [e]). *)
Lemma Hctx_F_init (e : F.expr) :
  rtc pure_prim_step (Hctx_F e) (HStack_F e).
Proof.
  rewrite /Hctx_F /FPR.primproph_run /FNR.nondet_run
          /ficus.language.effects.impl.nondet_run.go /deep_try_with.
  Fsteps.
  match goal with |- rtc _ ?x ?y => assert (x = y) as -> by reflexivity end.
  apply rtc_refl.
Qed.

(* Note: [go k (do: args)] forwards a non-Pick effect correctly (no loop): the
   [do:] is go's second argument, hence evaluated *before* go's beta-reduction,
   so the re-raised [Eff] escapes through [AppRCtx] to the enclosing handler. *)

(* Resolution of a [Pick] effect by the shallow pick-handler: the primitive
   [Pick] is chosen as [a], and the shallow handler reinstalls itself around the
   resumed continuation. *)
Lemma pick_resolve_F (a : bool) (k0 : ectx) :
  rtc Fstep_rel (HStack_F (Eff (PairV #nondet.EFF_PICK #()) k0))
                (HStack_F (fill k0 (Val #a))).
Proof.
  (* phase 1: pure reduction up to the stuck primitive [Pick] *)
  etrans.
  { apply rtc_pure_Fstep. unfold HStack_F, Hpick. Fsteps. apply rtc_refl. }
  (* phase 2: the primitive [Pick] chooses [a] *)
  eapply rtc_l.
  { match goal with
    | |- Fstep_rel ?e _ =>
      freshape e ltac:(fun k e' =>
        lazymatch e' with
        | Pick =>
          exists ([] : list observation);
          eapply (@Ectx_prim_step _ _ _ k Pick (Val (LitV (LitBool a))));
          [ reflexivity | reflexivity | apply (PickS a) ]
        end)
    end. }
  (* phase 3: reinstall the shallow handler and resume the continuation *)
  apply rtc_pure_Fstep. cbn [fill fill_frame]. unfold GO. Fsteps.
  match goal with |- rtc _ ?x ?y => assert (x = y) as -> by reflexivity end.
  apply rtc_refl.
Qed.

(* Resolution of an [Observe] effect: it is forwarded by the shallow pick-handler
   to the deep observe-handler, which fires the primitive [Observe] (recording
   the value) and reinstalls itself; the resumption re-enters the shallow handler. *)
Lemma observe_resolve_F (v : val) (k0 : ectx) :
  rtc Fstep_rel (HStack_F (Eff (PairV #primproph.EFF_OBSERVE v) k0))
                (HStack_F (fill k0 (Val #()))).
Proof.
  (* phase 1: forward through the shallow handler, into the deep observe-handler,
     up to the stuck primitive [Observe v] *)
  etrans.
  { apply rtc_pure_Fstep. unfold HStack_F, Hpick, Hobs, Hobs_clause. Fsteps. apply rtc_refl. }
  (* phase 2: the primitive [Observe] records [v] and returns [#()] *)
  eapply rtc_l.
  { match goal with
    | |- Fstep_rel ?e _ =>
      freshape e ltac:(fun k e' =>
        lazymatch e' with
        | Observe (Val ?w) =>
          exists ([w] : list observation);
          eapply (@Ectx_prim_step _ _ _ k (Observe (Val w)) (Val (LitV LitUnit)));
          [ reflexivity | reflexivity | apply ObserveS ]
        end)
    end. }
  (* phase 3: reinstall the deep handler, re-enter the shallow handler, resume *)
  apply rtc_pure_Fstep. cbn [fill fill_frame]. unfold GO, deep_try_with. Fsteps.
  match goal with |- rtc _ ?x ?y => assert (x = y) as -> by reflexivity end.
  apply rtc_refl.
Qed.

(* Termination: when the user program is a value, both run-handlers return it
   unchanged (their return clauses are the identity). *)
Lemma return_F (v : val) :
  rtc Fstep_rel (HStack_F (Val v)) (Val v).
Proof.
  apply rtc_pure_Fstep. unfold HStack_F, Rpick, Robs. Fsteps. apply rtc_refl.
Qed.

Lemma return_F_pure (v : val) :
  rtc pure_prim_step (HStack_F (Val v)) (Val v).
Proof.
  unfold HStack_F, Rpick, Robs. Fsteps. apply rtc_refl.
Qed.

(* The running handler stack is reducible whenever the user expression can make
   progress: it is reducible, a value (handler returns), or an effect (handler
   fires). Used to discharge not_stuck at non-stuck user-core points. *)
Lemma reducible_HStack_F (e : expr) :
  (reducible e () ∨ (∃ v, e = Val v) ∨ (∃ w ke, e = Eff w ke)) →
  reducible (HStack_F e) ().
Proof.
  unfold HStack_F. intros [Hred | [[v ->] | [w [ke ->]]]].
  - by apply (reducible_fill [TryWithCtx Hobs (Val Robs); TryWithCtx Hpick Rpick]).
  - apply (reducible_fill [TryWithCtx Hobs (Val Robs)]).
    eapply pure_prim_step_imp_reducible, pure_prim_step_TryWithVal.
  - apply (reducible_fill [TryWithCtx Hobs (Val Robs)]).
    eapply pure_prim_step_imp_reducible, pure_prim_step_TryWithEff.
Qed.

(* Any [Fstep_rel] reduct witnesses reducibility. *)
Lemma Fstep_rel_reducible e e' : Fstep_rel e e' → reducible e ().
Proof. intros [κs Hstep]. exists κs, e', (), []. by apply Hstep. Qed.

(* A pure step forces its successor: any [Fstep_rel] from a pure-reducible state
   lands on the unique pure reduct (via [pure_prim_step]'s determinism). *)
Lemma pure_step_unique e ep e' : pure_prim_step e ep → Fstep_rel e e' → e' = ep.
Proof. intros Hp [κs Hstep]. by destruct (pure_prim_step_det _ _ Hp _ _ Hstep). Qed.

(* Factoring a pure segment: any [Fstep_rel] reduct of [Fs] along a pure path to
   [Fe] is either still on the way to [Fe] or has passed it. *)
Lemma pure_rtc_safe Fs Fe F2 :
  rtc Fstep_rel Fs F2 → rtc pure_prim_step Fs Fe →
  rtc Fstep_rel F2 Fe ∨ rtc Fstep_rel Fe F2.
Proof.
  intros Hrtc. revert Fe. induction Hrtc as [Fs|Fs w F2 Hstep Hrtc IH]; intros Fe Hpure.
  - left. by apply rtc_pure_Fstep.
  - apply rtc_inv in Hpure as [->|(Fsp & Hp & Hpure')].
    + right. by econstructor; [exact Hstep|].
    + assert (w = Fsp) as -> by (eapply pure_step_unique; eauto).
      by apply IH.
Qed.

(* Inversion of one handler-stack step: either the user-core is a value or an
   effect (the handler is about to fire), or the step is a user-core step and the
   stack is reinstalled around the reduct. *)
Lemma hstack_step_inv e F3 :
  Fstep_rel (HStack_F e) F3 →
  (∃ v, e = Val v) ∨ (∃ w k, e = Eff w k) ∨ (∃ e', Fstep_rel e e' ∧ F3 = HStack_F e').
Proof.
  intros [κs Hstep].
  destruct (to_val e) as [v|] eqn:Hv.
  { left. exists v. symmetry. exact (of_to_val _ _ Hv). }
  destruct (to_eff e) as [[w k]|] eqn:He.
  { right; left. exists w, k. symmetry. exact (of_to_eff _ _ _ He). }
  right; right.
  unfold HStack_F in Hstep.
  destruct (Ectxi_prim_step_inv (TryWithCtx Hobs Robs) (TryWith e Hpick Rpick) κs F3
              eq_refl eq_refl Hstep) as (e' & Hstep' & ->).
  destruct (Ectxi_prim_step_inv (TryWithCtx Hpick Rpick) e κs e' Hv He Hstep')
    as (e'' & Hstep'' & ->).
  exists e''. split; [by exists κs | reflexivity].
Qed.

(* ----- Resolution segments factored as pure prefix / branch / pure suffix. -----
   The whole resolution is pure except the single primitive Pick/Observe step. *)

Definition PickState (k0 : ectx) : expr :=
  TryWith (App (App (Val GO) (Val (ContV k0))) Pick) Hobs Robs.
Definition PostPick (k0 : ectx) (a : bool) : expr :=
  TryWith (App (App (Val GO) (Val (ContV k0))) (Val (LitV (LitBool a)))) Hobs Robs.

(* The shallow Ficus handler never inspects the [Pick] payload, so the prefix
   reaches [PickState] for any payload [w2]. *)
Lemma pick_phase1 (k0 : ectx) (w2 : val) :
  rtc pure_prim_step (HStack_F (Eff (PairV #nondet.EFF_PICK w2) k0)) (PickState k0).
Proof.
  unfold HStack_F, Hpick, PickState. Fsteps. apply rtc_refl.
Qed.

Lemma pick_phase3 (k0 : ectx) (a : bool) :
  rtc pure_prim_step (PostPick k0 a) (HStack_F (fill k0 (Val #a))).
Proof.
  unfold PostPick. unfold GO at 1. Fsteps. apply rtc_refl.
Qed.

Lemma Pick_step_inv κs P' : prim_step Pick κs P' → ∃ a, P' = Val (LitV (LitBool a)).
Proof.
  inversion 1 as [k r r' Heq Heq' Hhead]. destruct k as [|f k]; cbn [fill] in Heq.
  - subst r. inversion Hhead; subst. by eexists.
  - exfalso. destruct f; cbn [fill_frame] in Heq; discriminate.
Qed.

Lemma PickState_step (k0 : ectx) F3 :
  Fstep_rel (PickState k0) F3 → ∃ a, F3 = PostPick k0 a.
Proof.
  intros [κs Hstep]. unfold PickState in Hstep.
  destruct (Ectxi_prim_step_inv (TryWithCtx Hobs Robs)
              (App (App (Val GO) (Val (ContV k0))) Pick) κs F3 eq_refl eq_refl Hstep)
    as (e' & Hstep' & ->).
  destruct (Ectxi_prim_step_inv (AppRCtx (App (Val GO) (Val (ContV k0)))) Pick κs e'
              eq_refl eq_refl Hstep') as (e'' & Hstep'' & ->).
  destruct (Pick_step_inv _ _ Hstep'') as [a ->].
  exists a. reflexivity.
Qed.

(* The deep-handler resumption continuation captured at the observe point. *)
Definition Ocont (k0 : ectx) : val :=
  (λ: "w", deep_try_with
             (λ: <>, (Val (ContV [AppRCtx (App (Val GO) (Val (ContV k0)))])) "w")
             Hobs_clause Robs)%V.
Definition ResolveState (k0 : ectx) (v : val) : expr :=
  (Observe (Val v) ;; App (Val (Ocont k0)) (Val #())).
Definition PostResolve (k0 : ectx) : expr :=
  (Val (LitV LitUnit) ;; App (Val (Ocont k0)) (Val #())).

Lemma observe_phase1 (k0 : ectx) (v : val) :
  rtc pure_prim_step (HStack_F (Eff (PairV #primproph.EFF_OBSERVE v) k0)) (ResolveState k0 v).
Proof.
  unfold HStack_F, Hpick, Hobs, Hobs_clause, ResolveState, Ocont. Fsteps. apply rtc_refl.
Qed.

Lemma observe_phase3 (k0 : ectx) :
  rtc pure_prim_step (PostResolve k0) (HStack_F (fill k0 (Val #()))).
Proof.
  unfold PostResolve, Ocont. unfold GO at 1. unfold deep_try_with at 1. Fsteps. apply rtc_refl.
Qed.

Lemma Observe_step_inv v κs e' : prim_step (Observe (Val v)) κs e' → e' = Val (LitV LitUnit).
Proof.
  inversion 1 as [k r r' Heq Heq' Hhead]. destruct k as [|f k]; cbn [fill] in Heq.
  - subst r. by inversion Hhead; subst.
  - exfalso. destruct f; cbn [fill_frame] in Heq; try discriminate.
    injection Heq as Heq. destruct k as [|f' k']; cbn [fill] in Heq.
    + subst r. by inversion Hhead.
    + destruct f'; cbn [fill_frame] in Heq; discriminate.
Qed.

Lemma resolve_step (k0 : ectx) (v : val) F3 :
  Fstep_rel (ResolveState k0 v) F3 → F3 = PostResolve k0.
Proof.
  intros [κs Hstep]. unfold ResolveState in Hstep.
  destruct (Ectxi_prim_step_inv (AppRCtx (Lam BAnon (App (Val (Ocont k0)) (Val #()))))
              (Observe (Val v)) κs F3 eq_refl eq_refl Hstep) as (e' & Hstep' & ->).
  by rewrite (Observe_step_inv _ _ _ Hstep').
Qed.

(* The branch points are reducible (the primitive fires), so they are not stuck. *)
Lemma reducible_Pick : reducible Pick ().
Proof.
  exists [], (Val (LitV (LitBool true))), (), [].
  apply (Ectx_prim_step _ [] _ [] Pick (Val (LitV (LitBool true)))); [done|done|apply PickS].
Qed.

Lemma reducible_Observe (v : val) : reducible (Observe (Val v)) ().
Proof.
  exists [v], (Val (LitV LitUnit)), (), [].
  apply (Ectx_prim_step _ [v] _ [] (Observe (Val v)) (Val (LitV LitUnit)));
    [done|done|apply ObserveS].
Qed.

Lemma PickState_reducible (k0 : ectx) : reducible (PickState k0) ().
Proof.
  unfold PickState.
  apply (reducible_fill [TryWithCtx Hobs Robs; AppRCtx (App (Val GO) (Val (ContV k0)))]).
  apply reducible_Pick.
Qed.

Lemma ResolveState_reducible (k0 : ectx) (v : val) : reducible (ResolveState k0 v) ().
Proof.
  unfold ResolveState.
  apply (reducible_fill [AppRCtx (Lam BAnon (App (Val (Ocont k0)) (Val #())))]).
  apply reducible_Observe.
Qed.
