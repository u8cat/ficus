(* tactics.v *)
(* This file is originally part of Hazel (program_logic/tactics.v), and it has
   been modified for Ficus.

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

(* In this file, we define simple tactics for manipulating a weakest
   precondition. In particular, we wish to automate two kinds of reasoning:
   the application of the bind rule and the application of the step rule.
*)

From iris.proofmode Require Import base string_ident classes environments.
From iris.proofmode Require Export ltac_tactics.
From pureficus.language Require Import peff_lang.
From pureficus.program_logic Require Export weakest_precondition ectx_rules basic_reasoning_rules.

(* ========================================================================== *)
(** Tactics. *)

Lemma tac_ewp_expr_eval `{!mirisGS Σ} Δ W1 W2 Ψ Φ e e' :
  (∀ (e'':=e'), e = e'') →
  envs_entails Δ (EWP e' @ W1,W2 <|Ψ|> {{ Φ }}) →
  envs_entails Δ (EWP e  @ W1,W2 <|Ψ|> {{ Φ }}).
Proof. by intros ->. Qed.

Lemma tac_ewp_ectx_expr_eval `{!mirisGS Σ} Δ K W1 W2 Ψ Φ e e' :
  (∀ (e'':=e'), e = e'') →
  envs_entails Δ (EWP[K] e' @ W1,W2 <|Ψ|> {{ Φ }}) →
  envs_entails Δ (EWP[K] e  @ W1,W2 <|Ψ|> {{ Φ }}).
Proof. by intros ->. Qed.

Tactic Notation "ewp_expr_eval" tactic3(t) :=
  iStartProof;
  lazymatch goal with
  | |- envs_entails _ (ewp_def ?W1 ?W2 ?e ?Ψ1 ?ϕ) =>
    notypeclasses refine (tac_ewp_expr_eval _ _ _ _ _ e _ _ _);
      [let x := fresh in intros x; t; unfold x; notypeclasses refine eq_refl|]
  | |- envs_entails _ (ewp_ectx_def ?K ?W1 ?W2 ?e ?Ψ1 ?ϕ) =>
    notypeclasses refine (tac_ewp_ectx_expr_eval _ _ _ _ _ _ e _ _ _);
      [let x := fresh in intros x; t; unfold x; notypeclasses refine eq_refl|]
  | _ => fail "ewp_expr_eval: not an 'ewp'"
  end.
Ltac ewp_expr_simpl := ewp_expr_eval simpl.

(* -------------------------------------------------------------------------- *)

(* Tactics [reshape_expr_*] reshape [e] to [fill K e'] such that [tac K e'] succeeds.
   When there exist multiple possible reshapings, [reshape_expr_least] chooses the least
   [e'] and [reshape_expr_greatest] chooses the greatest [e']. *)
Ltac reshape_expr_least e tac :=
  (* Context constructed by [add_item] has *smaller* context item in the front,
     while the context used by [fill] has *larger* context item in the front.
     For compatibility with [fill], the tactic reverses the context before calling [tac].*)
  let reverse_ctx k :=
    let rec go acc k :=
      match k with
      | []       => acc
      | ?f :: ?k => go (f :: acc) k
      end
    in
    go ([] : ectx) k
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

    | _                     => let k := reverse_ctx k in tac k e
  end
  with add_item f k e := go (f :: k) e || (let k := reverse_ctx k in tac k e)
  in go ([] : ectx) e.

Ltac reshape_expr_greatest e tac :=
  let reverse_ctx k :=
    let rec go acc k :=
      match k with
      | []       => acc
      | ?f :: ?k => go (f :: acc) k
      end
    in
    go ([] : ectx) k
  in
  let rec go k e :=
    match e with
    | _                     => let k := reverse_ctx k in tac k e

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
  end
  with add_item f k e := go (f :: k) e
  in go ([] : ectx) e.

(** [EWP]-Specific Tactics. *)

(* This class is a switch on whether [ewp_pure_core] unfolds function definitions. *)
Class UnfoldFunctionDefinition := { }.
Local Definition UnfoldFunctionDefinition_instance : UnfoldFunctionDefinition. Proof. done. Defined.

Ltac ewp_pure_core lemma e :=
  lazymatch e with
  (* | Val _ =>
     idtac
  | Do _ (Val _) =>
     idtac *)
  | TryWith (Val _) _ _ =>
     lemma; [apply restricted_prim_step_TryWithVal|]
  | Rec _ _ _ =>
     lemma; [apply restricted_prim_step_Rec|]
  | App (Val (RecV _ _ _)) (Val _) =>
     lemma; [apply restricted_prim_step_beta|]
  | App (Val (ContV _)) (Val _) =>
     lemma; [apply restricted_prim_step_Cont|]
  | App (Val ?v1) (Val ?v2) =>
    lazymatch goal with
    | H: UnfoldFunctionDefinition |- _ =>
      let Heq := fresh in
      assert (v1 = v1) as Heq by reflexivity;
      rewrite {2}/v1 in Heq;
      rewrite Heq; lemma; [apply restricted_prim_step_beta|]; rewrite -!Heq;
      clear Heq
    end
  | UnOp _ _ =>
     lemma; [apply restricted_prim_step_UnOp; first try reflexivity|]
  | BinOp _ _ _ =>
     lemma; [apply restricted_prim_step_BinOp; first try reflexivity|]
  | If (Val (LitV (LitBool _))) _ _ =>
     lemma; [apply restricted_prim_step_If|]
  | Pair (Val _) (Val _) =>
     lemma; [apply restricted_prim_step_Pair|]
  | Fst (Val (PairV _ _)) =>
     lemma; [apply restricted_prim_step_Fst|]
  | Snd (Val (PairV _ _)) =>
     lemma; [apply restricted_prim_step_Snd|]
  | InjL (Val _) =>
     lemma; [apply restricted_prim_step_InjL|]
  | InjR (Val _) =>
     lemma; [apply restricted_prim_step_InjR|]
  | Case (Val (InjLV _)) _ _ =>
     lemma; [apply restricted_prim_step_Case_InjL|]
  | Case (Val (InjRV _)) _ _ =>
     lemma; [apply restricted_prim_step_Case_InjR|]
  end.

Lemma tac_ewp_bind `{!mirisGS Σ} K W2 `{!NeutralEctx K} Δ W1 W3 Ψ Φ e f :
  f = (λ e, fill K e) → (* as an eta expanded hypothesis so that we can `simpl` it *)
  envs_entails Δ (EWP e @ W1, W2 <|Ψ|> {{ v, EWP f (Val v) @ W2,W3 <|Ψ|> {{ Φ }} }})%I →
  envs_entails Δ (EWP fill K e @ W1, W3 <|Ψ|> {{ Φ }}).
Proof. rewrite envs_entails_unseal=> -> ->. by apply: (ewp_bind K W2). Qed.

Lemma tac_ewp_ectx_bind `{!mirisGS Σ} Ko K W2 `{!NeutralEctx K} Δ W1 W3 Ψ Φ e f :
  f = (λ e, fill K e) → (* as an eta expanded hypothesis so that we can `simpl` it *)
  envs_entails Δ (EWP[Ko++K] e @ W1, W2 <|Ψ|> {{ v, ∀ K, EWP[K] f (Val v) @ W2,W3 <|Ψ|> {{ Φ }} }})%I →
  envs_entails Δ (EWP[Ko] fill K e @ W1, W3 <|Ψ|> {{ Φ }}).
Proof. rewrite envs_entails_unseal=> -> ->. by apply: (ewp_ectx_bind K W2). Qed.

Lemma tac_ewp_pure_bind `{!mirisGS Σ} K W2 Δ W1 W3 Ψ Φ e f :
  f = (λ e, fill K e) → (* as an eta expanded hypothesis so that we can `simpl` it *)
  envs_entails Δ (EWP e @ W1, W2 {{ v, EWP f (Val v) @ W2,W3 <|Ψ|> {{ Φ }} }})%I →
  envs_entails Δ (EWP fill K e @ W1, W3 <|Ψ|> {{ Φ }}).
Proof. rewrite envs_entails_unseal=> -> ->. by apply: (ewp_pure_bind K W2). Qed.

Lemma tac_ewp_ectx_pure_bind `{!mirisGS Σ} Ko K W2 Δ W1 W3 Ψ Φ e f :
  f = (λ e, fill K e) → (* as an eta expanded hypothesis so that we can `simpl` it *)
  envs_entails Δ (EWP[Ko++K] e @ W1, W2 {{ v, EWP[Ko] f (Val v) @ W2,W3 <|Ψ|> {{ Φ }} }})%I →
  envs_entails Δ (EWP[Ko] fill K e @ W1, W3 <|Ψ|> {{ Φ }}).
Proof. rewrite envs_entails_unseal=> -> ->. by apply: (ewp_ectx_pure_bind K W2). Qed.

Ltac ewp_bind_core k W :=
  let apply_bind_rule k W :=
    match eval hnf in k with
    | [] => idtac
    | _  => eapply (tac_ewp_bind k W);
      lazymatch goal with
      | |- _ = (λ e, fill _ e) => simpl; reflexivity
      | |- envs_entails _ _ => reduction.pm_prettify
      end
    end
  in

  apply_bind_rule k W.

Ltac ewp_ectx_bind_core k W :=
  let apply_bind_rule k W :=
    match eval hnf in k with
    | [] => idtac
    | _  => eapply (tac_ewp_ectx_bind _ k W);
      lazymatch goal with
      | |- _ = (λ e, fill _ e) => simpl; reflexivity
      | |- envs_entails _ _ => reduction.pm_prettify
      end
    end
  in

  apply_bind_rule k W.

Ltac ewp_pure_bind_core k W :=
  let apply_bind_rule k W :=
    match eval hnf in k with
    | [] => idtac
    | _  => eapply (tac_ewp_pure_bind k W);
      lazymatch goal with
      | |- _ = (λ e, fill _ e) => simpl; reflexivity
      | |- envs_entails _ _ => reduction.pm_prettify
      end
    end
  in

  apply_bind_rule k W.

Ltac ewp_ectx_pure_bind_core k W :=
  let apply_bind_rule k W :=
    match eval hnf in k with
    | [] => idtac
    | _  => eapply (tac_ewp_ectx_pure_bind _ k W);
      lazymatch goal with
      | |- _ = (λ e, fill _ e) => simpl; reflexivity
      | |- envs_entails _ _ => reduction.pm_prettify
      end
    end
  in

  apply_bind_rule k W.

Tactic Notation "ewp_bind" open_constr(efoc) :=
  iStartProof;
  lazymatch goal with
  | |- envs_entails _ (ewp_def ?W1 ?W2 ?e ?Ψ1 ?ϕ) =>
    first [ reshape_expr_least e ltac:(fun K e' =>
      lazymatch e' with
      | Val _ => fail "ewp_bind: cannot bind to value" (* don't bind value *)
      | _ => unify e' efoc; ewp_bind_core K W1
      end)
          | fail 1 "ewp_bind: cannot find" efoc "in" e ]
  | |- envs_entails _ (ewp_ectx_def ?Ko ?W1 ?W2 ?e ?Ψ1 ?ϕ) =>
    first [ reshape_expr_least e ltac:(fun K e' =>
      lazymatch e' with
      | Val _ => fail "ewp_bind: cannot bind to value" (* don't bind value *)
      | _ => unify e' efoc; ewp_ectx_bind_core K W1
      end)
          | fail 1 "ewp_bind: cannot find" efoc "in" e ]
  | _ => fail "ewp_bind: not an 'ewp'"
  end.

Tactic Notation "ewp_bind" open_constr(efoc) "with" uconstr(W3) :=
  iStartProof;
  lazymatch goal with
  | |- envs_entails _ (ewp_def ?W1 ?W2 ?e ?Ψ1 ?ϕ) =>
    first [ reshape_expr_least e ltac:(fun K e' =>
      lazymatch e' with
      | Val _ => fail "ewp_bind: cannot bind to value" (* don't bind value *)
      | _ => unify e' efoc; ewp_bind_core K W3
      end)
          | fail 1 "ewp_bind: cannot find" efoc "in" e ]
  | |- envs_entails _ (ewp_ectx_def ?Ko ?W1 ?W2 ?e ?Ψ1 ?ϕ) =>
    first [ reshape_expr_least e ltac:(fun K e' =>
      lazymatch e' with
      | Val _ => fail "ewp_bind: cannot bind to value" (* don't bind value *)
      | _ => unify e' efoc; ewp_ectx_bind_core K W3
      end)
          | fail 1 "ewp_bind: cannot find" efoc "in" e ]
  | _ => fail "ewp_bind: not an 'ewp'"
  end.

(* The complementary version of [ewp_bind] that finds the greatest expression matching [efoc]. *)
Tactic Notation "ewp_cobind" open_constr(efoc) :=
  iStartProof;
  lazymatch goal with
  | |- envs_entails _ (ewp_def ?W1 ?W2 ?e ?Ψ1 ?ϕ) =>
    first [ reshape_expr_greatest e ltac:(fun K e' =>
      lazymatch e' with
      | Val _ => fail "ewp_cobind: cannot bind to value" (* don't bind value *)
      | _ => unify e' efoc; ewp_bind_core K W1
      end)
          | fail 1 "ewp_cobind: cannot find" efoc "in" e ]
  | |- envs_entails _ (ewp_ectx_def ?Ko ?W1 ?W2 ?e ?Ψ1 ?ϕ) =>
    first [ reshape_expr_greatest e ltac:(fun K e' =>
      lazymatch e' with
      | Val _ => fail "ewp_cobind: cannot bind to value" (* don't bind value *)
      | _ => unify e' efoc; ewp_ectx_bind_core K W1
      end)
          | fail 1 "ewp_cobind: cannot find" efoc "in" e ]
  | _ => fail "ewp_cobind: not an 'ewp'"
  end.

Tactic Notation "ewp_cobind" open_constr(efoc) "with" uconstr(W3) :=
  iStartProof;
  lazymatch goal with
  | |- envs_entails _ (ewp_def ?W1 ?W2 ?e ?Ψ1 ?ϕ) =>
    first [ reshape_expr_greatest e ltac:(fun K e' =>
      lazymatch e' with
      | Val _ => fail "ewp_cobind: cannot bind to value" (* don't bind value *)
      | _ => unify e' efoc; ewp_bind_core K W3
      end)
          | fail 1 "ewp_cobind: cannot find" efoc "in" e ]
  | |- envs_entails _ (ewp_ectx_def ?Ko ?W1 ?W2 ?e ?Ψ1 ?ϕ) =>
    first [ reshape_expr_greatest e ltac:(fun K e' =>
      lazymatch e' with
      | Val _ => fail "ewp_cobind: cannot bind to value" (* don't bind value *)
      | _ => unify e' efoc; ewp_ectx_bind_core K W3
      end)
          | fail 1 "ewp_cobind: cannot find" efoc "in" e ]
  | _ => fail "ewp_cobind: not an 'ewp'"
  end.

Tactic Notation "ewp_pure_bind" open_constr(efoc) :=
  iStartProof;
  lazymatch goal with
  | |- envs_entails _ (ewp_def ?W1 ?W2 ?e ?Ψ1 ?ϕ) =>
    first [ reshape_expr_least e ltac:(fun K e' =>
      lazymatch e' with
      | Val _ => fail "ewp_pure_bind: cannot bind to value" (* don't bind value *)
      | _ => unify e' efoc; ewp_pure_bind_core K W1
      end)
          | fail 1 "ewp_pure_bind: cannot find" efoc "in" e ]
  | |- envs_entails _ (ewp_ectx_def ?Ko ?W1 ?W2 ?e ?Ψ1 ?ϕ) =>
    first [ reshape_expr_least e ltac:(fun K e' =>
      lazymatch e' with
      | Val _ => fail "ewp_pure_bind: cannot bind to value" (* don't bind value *)
      | _ => unify e' efoc; ewp_ectx_pure_bind_core K W1
      end)
          | fail 1 "ewp_pure_bind: cannot find" efoc "in" e ]
  | _ => fail "ewp_pure_bind: not an 'ewp'"
  end.

Tactic Notation "ewp_pure_bind" open_constr(efoc) "with" uconstr(W3) :=
  iStartProof;
  lazymatch goal with
  | |- envs_entails _ (ewp_def ?W1 ?W2 ?e ?Ψ1 ?ϕ) =>
    first [ reshape_expr_least e ltac:(fun K e' =>
      lazymatch e' with
      | Val _ => fail "ewp_pure_bind: cannot bind to value" (* don't bind value *)
      | _ => unify e' efoc; ewp_pure_bind_core K W3
      end)
          | fail 1 "ewp_pure_bind: cannot find" efoc "in" e ]
  | |- envs_entails _ (ewp_ectx_def ?Ko ?W1 ?W2 ?e ?Ψ1 ?ϕ) =>
    first [ reshape_expr_least e ltac:(fun K e' =>
      lazymatch e' with
      | Val _ => fail "ewp_pure_bind: cannot bind to value" (* don't bind value *)
      | _ => unify e' efoc; ewp_ectx_pure_bind_core K W3
      end)
          | fail 1 "ewp_pure_bind: cannot find" efoc "in" e ]
  | _ => fail "ewp_pure_bind: not an 'ewp'"
  end.

Tactic Notation "ewp_value" :=
  first [iApply ewp_ectx_value_wupd | iApply ewp_value_wupd];
  lazymatch goal with
  | |- envs_entails _ (wupd ?W ?W ((ewp_def ?W1 ?W2 ?e ?Ψ1 ?ϕ))) =>
      iModIntro
  | |- envs_entails _ (wupd ?W ?W ((ewp_ectx_def ?K ?W1 ?W2 ?e ?Ψ1 ?ϕ))) =>
      iModIntro
  | _ => idtac
  end.

Tactic Notation "ewp_pure" open_constr(efoc) :=
  iStartProof;
  lazymatch goal with
  | |- envs_entails _ (ewp_def ?W1 ?W2 ?e ?Ψ1 ?ϕ) =>
    first [ unify e efoc; ewp_value |
    unify e efoc; progress ewp_expr_simpl |
    reshape_expr_greatest e ltac:(
      fun K e' => unify e' efoc;
        ewp_pure_bind_core K W1;
        ewp_pure_core ltac:(iApply ewp_pure_step') e';
        try iNext;
        try ewp_value;
        try ewp_expr_simpl
      )
          | fail 1 "ewp_pure: cannot find" efoc "in" e ]
  | |- envs_entails _ (ewp_ectx_def ?Ko ?W1 ?W2 ?e ?Ψ1 ?ϕ) =>
    first [ unify e efoc; ewp_value |
    unify e efoc; progress ewp_expr_simpl |
    reshape_expr_greatest e ltac:(
      fun K e' => unify e' efoc;
        ewp_ectx_pure_bind_core K W1;
        ewp_pure_core ltac:(iApply ewp_ectx_pure_step') e';
        try iNext;
        try ewp_value;
        try ewp_expr_simpl
      )
          | fail 1 "ewp_pure: cannot find" efoc "in" e ]
  | _ => fail "ewp_pure: not an 'ewp'"
  end.

Tactic Notation "ewp_pure" := ewp_pure _.

Tactic Notation "ewp_pure" open_constr(efoc) "credit:" constr(Hcred) :=
  iStartProof;
  lazymatch goal with
  | |- envs_entails _ (ewp_def ?W1 ?W2 ?e ?Ψ1 ?ϕ) =>
    first [ unify e efoc; progress ewp_expr_simpl |
      reshape_expr_greatest e ltac:(
      fun K e' => unify e' efoc;
        ewp_pure_bind_core K W1;
        ewp_pure_core ltac:(iApply ewp_pure_step_lc') e';
        try iNext; iIntros Hcred;
        try ewp_value;
        try ewp_expr_simpl
      )
          | fail 1 "ewp_pure: cannot find" efoc "in" e ]
  | |- envs_entails _ (ewp_ectx_def ?Ko ?W1 ?W2 ?e ?Ψ1 ?ϕ) =>
    first [ unify e efoc; progress ewp_expr_simpl |
      reshape_expr_greatest e ltac:(
      fun K e' => unify e' efoc;
        ewp_ectx_pure_bind_core K W1;
        ewp_pure_core ltac:(iApply ewp_ectx_pure_step_lc') e';
        try iNext; iIntros Hcred;
        try ewp_value;
        try ewp_expr_simpl
      )
          | fail 1 "ewp_pure: cannot find" efoc "in" e ]
  | _ => fail "ewp_pure: not an 'ewp'"
  end.

Tactic Notation "ewp_pure" "credit:" constr(Hcred) := ewp_pure _ credit: Hcred.

Tactic Notation "ewp_rec" :=
  let H := fresh in
  assert (H := UnfoldFunctionDefinition_instance);
  ewp_pure (App _ _);
  clear H.
Tactic Notation "ewp_lam" := ewp_rec.

Tactic Notation "ewp_pures" := repeat ewp_pure.

Tactic Notation "ewp_pures" "credit:" constr(Hcred) :=
  ewp_pure credit: Hcred;
  repeat (ewp_pure credit: "f41ce13b279e215d"; iCombine Hcred "f41ce13b279e215d" as Hcred).

Tactic Notation "ewp_apply" open_constr(lem) :=
  iStartProof;
  lazymatch goal with
  | |- envs_entails _ (ewp_def ?W1 ?W2 ?e ?Ψ1 ?ϕ) =>
    first [ reshape_expr_greatest e ltac:(
      fun K e' => ewp_bind_core K W1;
        iApply lem;
        try iNext
        (*; ewp_expr_simpl *)
      )
          | let P := type of lem in fail 1 "ewp_apply: cannot apply" lem "in" P ]
  | |- envs_entails _ (ewp_ectx_def ?Ko ?W1 ?W2 ?e ?Ψ1 ?ϕ) =>
    first [ reshape_expr_greatest e ltac:(
      fun K e' =>
        first [ewp_ectx_pure_bind_core K W1; iApply lem |
          ewp_ectx_bind_core K W1; iApply lem];
        try iNext
        (*; ewp_expr_simpl *)
      )
          | let P := type of lem in fail 1 "ewp_apply: cannot apply" lem "in" P ]
  | _ => fail "ewp_apply: not an 'ewp'"
  end.

Tactic Notation "ewp_apply" open_constr(lem) "as" constr(pat) :=
  ewp_apply lem; last iIntros pat.
Tactic Notation "ewp_apply" open_constr(lem) "as" "(" simple_intropattern(x1) ")"
    constr(pat) :=
  ewp_apply lem; last iIntros ( x1 ) pat.
Tactic Notation "ewp_apply" open_constr(lem) "as" "(" simple_intropattern(x1)
    simple_intropattern(x2) ")" constr(pat) :=
  ewp_apply lem; last iIntros ( x1 x2 ) pat.
Tactic Notation "ewp_apply" open_constr(lem) "as" "(" simple_intropattern(x1)
    simple_intropattern(x2) simple_intropattern(x3) ")" constr(pat) :=
  ewp_apply lem; last iIntros ( x1 x2 x3 ) pat.
Tactic Notation "ewp_apply" open_constr(lem) "as" "(" simple_intropattern(x1)
    simple_intropattern(x2) simple_intropattern(x3) simple_intropattern(x4) ")"
    constr(pat) :=
  ewp_apply lem; last iIntros ( x1 x2 x3 x4 ) pat.
Tactic Notation "ewp_apply" open_constr(lem) "as" "(" simple_intropattern(x1)
    simple_intropattern(x2) simple_intropattern(x3) simple_intropattern(x4)
    simple_intropattern(x5) ")" constr(pat) :=
  ewp_apply lem; last iIntros ( x1 x2 x3 x4 x5 ) pat.
Tactic Notation "ewp_apply" open_constr(lem) "as" "(" simple_intropattern(x1)
    simple_intropattern(x2) simple_intropattern(x3) simple_intropattern(x4)
    simple_intropattern(x5) simple_intropattern(x6) ")" constr(pat) :=
  ewp_apply lem; last iIntros ( x1 x2 x3 x4 x5 x6 ) pat.
Tactic Notation "ewp_apply" open_constr(lem) "as" "(" simple_intropattern(x1)
    simple_intropattern(x2) simple_intropattern(x3) simple_intropattern(x4)
    simple_intropattern(x5) simple_intropattern(x6) simple_intropattern(x7) ")"
    constr(pat) :=
  ewp_apply lem; last iIntros ( x1 x2 x3 x4 x5 x6 x7 ) pat.
Tactic Notation "ewp_apply" open_constr(lem) "as" "(" simple_intropattern(x1)
    simple_intropattern(x2) simple_intropattern(x3) simple_intropattern(x4)
    simple_intropattern(x5) simple_intropattern(x6) simple_intropattern(x7)
    simple_intropattern(x8) ")" constr(pat) :=
  ewp_apply lem; last iIntros ( x1 x2 x3 x4 x5 x6 x7 x8 ) pat.
Tactic Notation "ewp_apply" open_constr(lem) "as" "(" simple_intropattern(x1)
    simple_intropattern(x2) simple_intropattern(x3) simple_intropattern(x4)
    simple_intropattern(x5) simple_intropattern(x6) simple_intropattern(x7)
    simple_intropattern(x8) simple_intropattern(x9) ")" constr(pat) :=
  ewp_apply lem; last iIntros ( x1 x2 x3 x4 x5 x6 x7 x8 x9 ) pat.
Tactic Notation "ewp_apply" open_constr(lem) "as" "(" simple_intropattern(x1)
    simple_intropattern(x2) simple_intropattern(x3) simple_intropattern(x4)
    simple_intropattern(x5) simple_intropattern(x6) simple_intropattern(x7)
    simple_intropattern(x8) simple_intropattern(x9) simple_intropattern(x10) ")"
    constr(pat) :=
  ewp_apply lem; last iIntros ( x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 ) pat.

Tactic Notation "ewp_apply" open_constr(lem) "with" uconstr(W3) :=
  iStartProof;
  lazymatch goal with
  | |- envs_entails _ (ewp_def ?W1 ?W2 ?e ?Ψ1 ?ϕ) =>
    first [ reshape_expr_greatest e ltac:(
      fun K e' => ewp_bind_core K W3;
        iApply lem;
        try iNext
        (*; ewp_expr_simpl *)
      )
          | let P := type of lem in fail 1 "ewp_apply: cannot apply" lem "in" P ]
  | |- envs_entails _ (ewp_ectx_def ?Ko ?W1 ?W2 ?e ?Ψ1 ?ϕ) =>
    first [ reshape_expr_greatest e ltac:(
      fun K e' =>
        first [ ewp_ectx_pure_bind_core K W3; iApply lem |
          ewp_ectx_bind_core K W3; iApply lem];
        try iNext
        (*; ewp_expr_simpl *)
      )
          | let P := type of lem in fail 1 "ewp_apply: cannot apply" lem "in" P ]
  | _ => fail "ewp_apply: not an 'ewp'"
  end.

Tactic Notation "ewp_apply" open_constr(lem) "with" uconstr(W3) "as" constr(pat) :=
  ewp_apply lem with W3; last iIntros pat.
Tactic Notation "ewp_apply" open_constr(lem) "with" uconstr(W3) "as" "(" simple_intropattern(x1) ")"
    constr(pat) :=
  ewp_apply lem with W3; last iIntros ( x1 ) pat.
Tactic Notation "ewp_apply" open_constr(lem) "with" uconstr(W3) "as" "(" simple_intropattern(x1)
    simple_intropattern(x2) ")" constr(pat) :=
  ewp_apply lem with W3; last iIntros ( x1 x2 ) pat.
Tactic Notation "ewp_apply" open_constr(lem) "with" uconstr(W3) "as" "(" simple_intropattern(x1)
    simple_intropattern(x2) simple_intropattern(x3) ")" constr(pat) :=
  ewp_apply lem with W3; last iIntros ( x1 x2 x3 ) pat.
Tactic Notation "ewp_apply" open_constr(lem) "with" uconstr(W3) "as" "(" simple_intropattern(x1)
    simple_intropattern(x2) simple_intropattern(x3) simple_intropattern(x4) ")"
    constr(pat) :=
  ewp_apply lem with W3; last iIntros ( x1 x2 x3 x4 ) pat.
Tactic Notation "ewp_apply" open_constr(lem) "with" uconstr(W3) "as" "(" simple_intropattern(x1)
    simple_intropattern(x2) simple_intropattern(x3) simple_intropattern(x4)
    simple_intropattern(x5) ")" constr(pat) :=
  ewp_apply lem with W3; last iIntros ( x1 x2 x3 x4 x5 ) pat.
Tactic Notation "ewp_apply" open_constr(lem) "with" uconstr(W3) "as" "(" simple_intropattern(x1)
    simple_intropattern(x2) simple_intropattern(x3) simple_intropattern(x4)
    simple_intropattern(x5) simple_intropattern(x6) ")" constr(pat) :=
  ewp_apply lem with W3; last iIntros ( x1 x2 x3 x4 x5 x6 ) pat.
Tactic Notation "ewp_apply" open_constr(lem) "with" uconstr(W3) "as" "(" simple_intropattern(x1)
    simple_intropattern(x2) simple_intropattern(x3) simple_intropattern(x4)
    simple_intropattern(x5) simple_intropattern(x6) simple_intropattern(x7) ")"
    constr(pat) :=
  ewp_apply lem with W3; last iIntros ( x1 x2 x3 x4 x5 x6 x7 ) pat.
Tactic Notation "ewp_apply" open_constr(lem) "with" uconstr(W3) "as" "(" simple_intropattern(x1)
    simple_intropattern(x2) simple_intropattern(x3) simple_intropattern(x4)
    simple_intropattern(x5) simple_intropattern(x6) simple_intropattern(x7)
    simple_intropattern(x8) ")" constr(pat) :=
  ewp_apply lem with W3; last iIntros ( x1 x2 x3 x4 x5 x6 x7 x8 ) pat.
Tactic Notation "ewp_apply" open_constr(lem) "with" uconstr(W3) "as" "(" simple_intropattern(x1)
    simple_intropattern(x2) simple_intropattern(x3) simple_intropattern(x4)
    simple_intropattern(x5) simple_intropattern(x6) simple_intropattern(x7)
    simple_intropattern(x8) simple_intropattern(x9) ")" constr(pat) :=
  ewp_apply lem with W3; last iIntros ( x1 x2 x3 x4 x5 x6 x7 x8 x9 ) pat.
Tactic Notation "ewp_apply" open_constr(lem) "with" uconstr(W3) "as" "(" simple_intropattern(x1)
    simple_intropattern(x2) simple_intropattern(x3) simple_intropattern(x4)
    simple_intropattern(x5) simple_intropattern(x6) simple_intropattern(x7)
    simple_intropattern(x8) simple_intropattern(x9) simple_intropattern(x10) ")"
    constr(pat) :=
  ewp_apply lem with W3; last iIntros ( x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 ) pat.

(* -------------------------------------------------------------------------- *)
(** Tests. *)

From iris.program_logic Require Import weakestpre.

Section tests.
  Context `{!mirisGS Σ}.

  Goal ∀ Ψ, ⊢
    EWP
      (λ: <>, λ: <>, if: (#true && #false) then #() #() else #())%E #true #()
    <| Ψ |>{{ y, ⌜ y = #() ⌝ ∗ £ 6 }}.
  Proof. iIntros (?). ewp_pures credit: "H". by iFrame. Qed.

  Local Definition f_test := (λ: <>, #1)%V.
  Goal ∀ Ψ, ⊢
    EWP f_test #() <| Ψ |> {{ y, ⌜ y = #1 ⌝ }}.
  Proof. iIntros (?). Fail ewp_pure. by ewp_lam. Qed.

  Goal ∀ K Ψ, ⊢
    EWP[K]
      (λ: <>, λ: <>, if: (#true && #false) then #() #() else #())%E #true #()
    <| Ψ |>{{ y, ⌜ y = #() ⌝ ∗ £ 6 }}.
  Proof. iIntros (??). ewp_pures credit: "H". by iFrame. Qed.
End tests.
