(* spec_ewp_tactics.v *)
(* This file is part of Ficus. Parts of this file are adapted from Hazel
   (program_logic/tactics.v).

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

   Because in this project we study more than one notion of weakest
   precondition, we try to achieve modularity with respect to the underlying
   definition of this notion. Therefore, we parameterize the core tactics with
   the lemma that proves either the bind rule or the step rule for the
   corresponding notion of weakest precondition.
*)

From iris.proofmode Require Import base ltac_tactics string_ident classes.
From ficus.language Require Import peff_lang.
From ficus.rel_logic Require Export spec_ewp.

(* ========================================================================== *)
(** Tactics. *)

(* -------------------------------------------------------------------------- *)

(* Tactics [reshape_expr_*] reshape [e] to [fill K e'] such that [tac K e'] succeeds.
   When there exist multiple possible reshapings, [reshape_expr_least] chooses the least
   [e'] and [reshape_expr_greatest] chooses the greatest [e']. *)
Ltac reshape_expr_least e tac :=
  (* Context constructed by [add_item] has *small* context item in the front,
     while the context used by [fill] has *large* context item in the front.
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
  end
  with add_item f k e := go (f :: k) e
  in go ([] : ectx) e.

(** [SEWP]-Specific Tactics. *)

(* This class is a switch on whether [sewp_pure_core] unfolds function definitions. *)
Class UnfoldFunctionDefinition := { }.
Local Definition UnfoldFunctionDefinition_instance : UnfoldFunctionDefinition. Proof. done. Defined.

Ltac sewp_pure_core lemma e :=
  lazymatch e with
  (* | Val _ =>
     idtac
  | Do _ (Val _) =>
     idtac *)
  | TryWith (Val _) _ _ =>
     lemma; [apply pure_prim_step_TryWithVal|]
  | Rec _ _ _ =>
     lemma; [apply pure_prim_step_Rec|]
  | App (Val (RecV _ _ _)) (Val _) =>
     lemma; [apply pure_prim_step_beta|]
  | App (Val (ContV _)) (Val _) =>
     lemma; [apply pure_prim_step_Cont|]
  | App (Val ?v1) (Val ?v2) =>
    lazymatch goal with
    | H: UnfoldFunctionDefinition |- _ =>
      rewrite /v1; lemma; [apply pure_prim_step_beta|]; rewrite -/v1
    end
  | UnOp _ _ =>
     lemma; [apply pure_prim_step_UnOp|]
  | BinOp _ _ _ =>
     lemma; [by apply pure_prim_step_BinOp|]
  | If (Val (LitV (LitBool _))) _ _ =>
     lemma; [apply pure_prim_step_If|]
  | Pair (Val _) (Val _) =>
     lemma; [apply pure_prim_step_Pair|]
  | Fst (Val (PairV _ _)) =>
     lemma; [apply pure_prim_step_Fst|]
  | Snd (Val (PairV _ _)) =>
     lemma; [apply pure_prim_step_Snd|]
  | InjL (Val _) =>
     lemma; [apply pure_prim_step_InjL|]
  | InjR (Val _) =>
     lemma; [apply pure_prim_step_InjR|]
  | Case (Val (InjLV _)) _ _ =>
     lemma; [apply pure_prim_step_Case_InjL|]
  | Case (Val (InjRV _)) _ _ =>
     lemma; [apply pure_prim_step_Case_InjR|]
  end.

Ltac sewp_bind_core k :=
  let apply_bind_rule k :=
    match k with
    | []     => idtac
    | _ :: _ =>
       iApply (sewp_bind k); [done|]
    end
  in

  apply_bind_rule k.

Tactic Notation "sewp_bind" open_constr(efoc) :=
  iStartProof;
  lazymatch goal with
  | |- @environments.envs_entails _ _ (sewp ?e ?W ?Ψ ?ϕ) =>
    first [ reshape_expr_least e ltac:(fun K e' =>
      lazymatch e' with
      | Val _ => fail "sewp_bind: cannot bind to value" (* don't bind value *)
      | _ => unify e' efoc; sewp_bind_core K
      end)
          | fail 1 "sewp_bind: cannot find" efoc "in" e ]
  | _ => fail "sewp_bind: not a 'sewp'"
  end.

Tactic Notation "sewp_pure" open_constr(efoc) :=
  iStartProof;
  lazymatch goal with
  | |- @environments.envs_entails _ _ (sewp ?e ?W ?Ψ ?ϕ) =>
    let e := eval simpl in e in
    first [ reshape_expr_greatest e ltac:(
      fun K e' => unify e' efoc;
        sewp_bind_core K;
        sewp_pure_core ltac:(iApply sewp_pure_step) e';
        iSimpl;
        try iNext;
        try iApply sewp_value
      )
          | fail 1 "sewp_pure: cannot find" efoc "in" e ]
  | _ => fail "sewp_pure: not a 'sewp'"
  end.

Tactic Notation "sewp_pure" := sewp_pure _.

Tactic Notation "sewp_pure" open_constr(efoc) "credit:" constr(Hcred) :=
  iStartProof;
  lazymatch goal with
  | |- @environments.envs_entails _ _ (sewp ?e ?W ?Ψ ?ϕ) =>
    let e := eval simpl in e in
    first [ reshape_expr_greatest e ltac:(
      fun K e' => unify e' efoc;
        sewp_bind_core K;
        sewp_pure_core ltac:(iApply sewp_pure_step) e';
        iSimpl;
        try iApply sewp_value
      )
          | fail 1 "sewp_pure: cannot find" efoc "in" e ]
  | _ => fail "sewp_pure: not a 'sewp'"
  end.

Tactic Notation "sewp_pure" "credit:" constr(Hcred) := sewp_pure _ credit: Hcred.

Tactic Notation "sewp_rec" :=
  let H := fresh in
  assert (H := UnfoldFunctionDefinition_instance);
  sewp_pure (App _ _);
  clear H.
Tactic Notation "sewp_lam" := sewp_rec.

Tactic Notation "sewp_pures" := repeat sewp_pure.

Tactic Notation "sewp_pures" "credit:" constr(Hcred) :=
  sewp_pure credit: Hcred;
  repeat (sewp_pure credit: "f41ce13b279e215d"; iCombine Hcred "f41ce13b279e215d" as Hcred).

Tactic Notation "sewp_apply" open_constr(lem) :=
  iStartProof;
  lazymatch goal with
  | |- @environments.envs_entails _ _ (sewp ?e ?W ?Ψ ?ϕ) =>
    first [ reshape_expr_greatest e ltac:(
      fun K e' => sewp_bind_core K;
        iApply lem;
        try iNext;
        try iEval (simpl (fill _ _))
      )
          | let P := type of lem in fail 1 "sewp_apply: cannot apply" lem "in" P ]
  | _ => fail "sewp_apply: not a 'sewp'"
  end.

Tactic Notation "sewp_apply" open_constr(lem) "as" constr(pat) :=
  sewp_apply lem; last iIntros pat.
Tactic Notation "sewp_apply" open_constr(lem) "as" "(" simple_intropattern(x1) ")"
    constr(pat) :=
  sewp_apply lem; last iIntros ( x1 ) pat.
Tactic Notation "sewp_apply" open_constr(lem) "as" "(" simple_intropattern(x1)
    simple_intropattern(x2) ")" constr(pat) :=
  sewp_apply lem; last iIntros ( x1 x2 ) pat.
Tactic Notation "sewp_apply" open_constr(lem) "as" "(" simple_intropattern(x1)
    simple_intropattern(x2) simple_intropattern(x3) ")" constr(pat) :=
  sewp_apply lem; last iIntros ( x1 x2 x3 ) pat.
Tactic Notation "sewp_apply" open_constr(lem) "as" "(" simple_intropattern(x1)
    simple_intropattern(x2) simple_intropattern(x3) simple_intropattern(x4) ")"
    constr(pat) :=
  sewp_apply lem; last iIntros ( x1 x2 x3 x4 ) pat.
Tactic Notation "sewp_apply" open_constr(lem) "as" "(" simple_intropattern(x1)
    simple_intropattern(x2) simple_intropattern(x3) simple_intropattern(x4)
    simple_intropattern(x5) ")" constr(pat) :=
  sewp_apply lem; last iIntros ( x1 x2 x3 x4 x5 ) pat.
Tactic Notation "sewp_apply" open_constr(lem) "as" "(" simple_intropattern(x1)
    simple_intropattern(x2) simple_intropattern(x3) simple_intropattern(x4)
    simple_intropattern(x5) simple_intropattern(x6) ")" constr(pat) :=
  sewp_apply lem; last iIntros ( x1 x2 x3 x4 x5 x6 ) pat.
Tactic Notation "sewp_apply" open_constr(lem) "as" "(" simple_intropattern(x1)
    simple_intropattern(x2) simple_intropattern(x3) simple_intropattern(x4)
    simple_intropattern(x5) simple_intropattern(x6) simple_intropattern(x7) ")"
    constr(pat) :=
  sewp_apply lem; last iIntros ( x1 x2 x3 x4 x5 x6 x7 ) pat.
Tactic Notation "sewp_apply" open_constr(lem) "as" "(" simple_intropattern(x1)
    simple_intropattern(x2) simple_intropattern(x3) simple_intropattern(x4)
    simple_intropattern(x5) simple_intropattern(x6) simple_intropattern(x7)
    simple_intropattern(x8) ")" constr(pat) :=
  sewp_apply lem; last iIntros ( x1 x2 x3 x4 x5 x6 x7 x8 ) pat.
Tactic Notation "sewp_apply" open_constr(lem) "as" "(" simple_intropattern(x1)
    simple_intropattern(x2) simple_intropattern(x3) simple_intropattern(x4)
    simple_intropattern(x5) simple_intropattern(x6) simple_intropattern(x7)
    simple_intropattern(x8) simple_intropattern(x9) ")" constr(pat) :=
  sewp_apply lem; last iIntros ( x1 x2 x3 x4 x5 x6 x7 x8 x9 ) pat.
Tactic Notation "sewp_apply" open_constr(lem) "as" "(" simple_intropattern(x1)
    simple_intropattern(x2) simple_intropattern(x3) simple_intropattern(x4)
    simple_intropattern(x5) simple_intropattern(x6) simple_intropattern(x7)
    simple_intropattern(x8) simple_intropattern(x9) simple_intropattern(x10) ")"
    constr(pat) :=
  sewp_apply lem; last iIntros ( x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 ) pat.
