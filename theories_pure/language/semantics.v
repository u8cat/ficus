(* semantics.v *)
(* This file is originally part of Hazel (language/semantics.v), and it has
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

(* This file formalizes the small-step operational semantics of [peff_lang] as
   a relation on expressions. The semantics is mostly standard except for the
   constructs related to effects and handlers:

   (1) The construct [Eff v k] formalizes the capture of the evaluation
       context in a small-step semantics. If [Eff v k] evaluates under
       a frame [f] different from a handler, then [Eff v k] reduces to
       [Eff v (f :: k)] in one step. When [Eff v k] "reaches a handler"
       (i.e., when the surrounding evaluation frame is a handler), the
       expression [TryWith (Eff v k) h r] reduces to [h v (ContV k)].
       In sum, we have the following rules:

                  f (Eff v k) --> Eff v (f :: k)
        TryWith (Eff v k) h r --> h v (ContV k)

   (2) The construct [ContV k] reduces to [fill k v] (the "filling of the
       context [k] with [v]") when applied to a value [v]. In sum,
       we have the following rule:

                      ContV k v --> fill k v

*)

From stdpp Require Export coPset.
From pureficus.language Require Import syntax.

(* ========================================================================== *)
(** * Preliminary Definitions. *)

(* -------------------------------------------------------------------------- *)
(** Frames. *)

Definition fill_frame (f : frame) (e : expr) : expr :=
  match f with
  | AppLCtx v2 =>
      App e (of_val v2)
  | AppRCtx e1 =>
      App e1 e
  | DoCtx =>
      Do e
  | TryWithCtx e2 e3 =>
      TryWith e e2 e3
  | UnOpCtx op =>
      UnOp op e
  | BinOpLCtx op v2 =>
      BinOp op e (Val v2)
  | BinOpRCtx op e1 =>
      BinOp op e1 e
  | IfCtx e1 e2 =>
      If e e1 e2
  | PairLCtx v2 =>
      Pair e (Val v2)
  | PairRCtx e1 =>
      Pair e1 e
  | FstCtx =>
      Fst e
  | SndCtx =>
      Snd e
  | InjLCtx =>
      InjL e
  | InjRCtx =>
      InjR e
  | CaseCtx e1 e2 =>
      Case e e1 e2
  | LabelCtx =>
      Label e
  end.


(* -------------------------------------------------------------------------- *)
(** Properties of [fill_frame]. *)

Instance fill_frame_inj f : Inj (=) (=) (fill_frame f).
Proof. induction f; intros ???; simplify_eq/=; auto with f_equal. Qed.

Lemma fill_frame_val f e : to_val (fill_frame f e) = None.
Proof. induction f; simplify_option_eq; eauto. Qed.

Lemma fill_frame_eff f e : to_eff (fill_frame f e) = None.
Proof. induction f; simplify_option_eq; eauto. Qed.

Lemma fill_frame_no_val_inj f1 f2 e1 e2 :
  to_val e1 = None → to_val e2 = None →
    fill_frame f1 e1 = fill_frame f2 e2 → f1 = f2.
Proof. revert f1. induction f2=>f1; induction f1; naive_solver eauto with f_equal. Qed.


(* -------------------------------------------------------------------------- *)
(** Contexts. *)

Fixpoint fill (k : ectx) (e : expr) : expr :=
  match k with [] => e | f :: k => fill_frame f (fill k e) end.


(* -------------------------------------------------------------------------- *)
(** Properties of [fill]. *)

Instance fill_inj k : Inj (=) (=) (fill k).
Proof. induction k; intros ???; simplify_eq/=; auto with f_equal. Qed.

Lemma fill_app k k' e : fill (k ++ k') e = fill k (fill k' e).
Proof. by induction k as [|f k IHk]; simpl; [|rewrite IHk]. Qed.

Lemma fill_val k e v : to_val (fill k e) = Some v → k = [] ∧ e = Val v.
Proof.
  destruct k as [|f k].
  - by intro H; rewrite (of_to_val _ _ H).
  - by destruct f; naive_solver.
Qed.

Lemma fill_val' k e v : fill k e = Val v → k = [] ∧ e = Val v.
Proof. intros Heq; apply (fill_val _ e v). by rewrite Heq. Qed.

Lemma fill_not_val k e : to_val e = None → to_val (fill k e) = None.
Proof. induction k as [|f k]; eauto. intros ?; by apply fill_frame_val. Qed.

Lemma fill_not_eff k e : to_eff e = None → to_eff (fill k e) = None.
Proof.
  induction k as [|f k]; eauto.
  induction f; simplify_option_eq; eauto.
Qed.

Lemma fill_eff k e v k' :
  to_eff (fill k e) = Some (v, k') → k = [] ∧ e = Eff v k'.
Proof.
  destruct k as [|f k].
  - intros Heq. by rewrite (of_to_eff _ _ _ Heq).
  - by rewrite fill_frame_eff.
Qed.

Lemma fill_eff' k e v k' : fill k e = of_eff v k' → k = [] ∧ e = Eff v k'.
Proof. intros Heq. apply fill_eff. by rewrite Heq. Qed.


(* -------------------------------------------------------------------------- *)
(** Substitution. *)

Fixpoint subst (x : string) (v : val) (e : expr) : expr :=
  match e with
  | Val _ =>
      e
  | Var y =>
      if decide (x = y) then Val v else Var y
  | Do e =>
      Do (subst x v e)
  | Eff _ _ =>
      e
  | TryWith e1 e2 e3 =>
      TryWith (subst x v e1) (subst x v e2) (subst x v e3)
  | Rec f y e =>
      Rec f y $ if decide (BNamed x ≠ f ∧ BNamed x ≠ y) then subst x v e else e
  | App e1 e2 =>
      App (subst x v e1) (subst x v e2)
  | UnOp op e =>
      UnOp op (subst x v e)
  | BinOp op e1 e2 =>
      BinOp op (subst x v e1) (subst x v e2)
  | If e0 e1 e2 =>
      If (subst x v e0) (subst x v e1) (subst x v e2)
  | Pair e1 e2 =>
      Pair (subst x v e1) (subst x v e2)
  | Fst e =>
      Fst (subst x v e)
  | Snd e =>
      Snd (subst x v e)
  | InjL e =>
      InjL (subst x v e)
  | InjR e =>
      InjR (subst x v e)
  | Case e0 e1 e2 =>
      Case (subst x v e0) (subst x v e1) (subst x v e2)
  | Label e =>
      Label (subst x v e)
  end.

Definition subst' (mx : binder) (v : val) : expr → expr :=
  match mx with BNamed x => subst x v | BAnon => id end.


(* ========================================================================== *)
(** * Reduction Relation. *)

(* Semantics of unary operations. *)
Definition un_op_eval (op : un_op) (v : val) : option val :=
  match op, v with
  | NegOp, LitV (LitBool b) =>
      Some $ LitV $ LitBool (negb b)
  | NegOp, LitV (LitInt n) =>
      Some $ LitV $ LitInt (Z.lnot n)
  | MinusUnOp, LitV (LitInt n) =>
      Some $ LitV $ LitInt (- n)
  | _, _ =>
      None
  end.

(* Semantics of binary operations on integers. *)
Definition bin_op_eval_int (op : bin_op) (n1 n2 : Z) : option base_lit :=
  match op with
  | PlusOp =>
      Some $ LitInt (n1 + n2)
  | MinusOp =>
      Some $ LitInt (n1 - n2)
  | MultOp =>
      Some $ LitInt (n1 * n2)
  | QuotOp =>
      Some $ LitInt (n1 `quot` n2)
  | RemOp =>
      Some $ LitInt (n1 `rem` n2)
  | AndOp =>
      Some $ LitInt (Z.land n1 n2)
  | OrOp =>
      Some $ LitInt (Z.lor n1 n2)
  | XorOp =>
      Some $ LitInt (Z.lxor n1 n2)
  | ShiftLOp =>
      Some $ LitInt (n1 ≪ n2)
  | ShiftROp =>
      Some $ LitInt (n1 ≫ n2)
  | LeOp =>
      Some $ LitBool (bool_decide (n1 ≤ n2))
  | LtOp =>
      Some $ LitBool (bool_decide (n1 < n2))
  | EqOp =>
      Some $ LitBool (bool_decide (n1 = n2))
  end%Z.

(* Semantics of binary operations on Booleans. *)
Definition bin_op_eval_bool (op : bin_op) (b1 b2 : bool) : option base_lit :=
  match op with
  | PlusOp | MinusOp | MultOp | QuotOp | RemOp =>
      None (* Arithmetic *)
  | AndOp =>
      Some (LitBool (b1 && b2))
  | OrOp =>
      Some (LitBool (b1 || b2))
  | XorOp =>
      Some (LitBool (xorb b1 b2))
  | ShiftLOp | ShiftROp =>
      None (* Shifts *)
  | LeOp | LtOp =>
      None (* Inequality *)
  | EqOp =>
      Some (LitBool (bool_decide (b1 = b2)))
  end.

(* Semantics of binary operations. *)
Definition bin_op_eval (op : bin_op) (v1 v2 : val) : option val :=
  if decide (op = EqOp) then
    Some $ LitV $ LitBool $ bool_decide (v1 = v2)
  else
    match v1, v2 with
    | LitV (LitInt n1), LitV (LitInt n2) =>
        LitV <$> bin_op_eval_int op n1 n2
    | LitV (LitBool b1), LitV (LitBool b2) =>
        LitV <$> bin_op_eval_bool op b1 b2
    | _, _ =>
        None
    end.

(* Base-reduction relation. *)
Inductive head_step : expr → expr → Prop :=
  (* Lambda. *)
  | RecS f x e :
     head_step (Rec f x e) (Val $ RecV f x e)
  (* Pair. *)
  | PairS v1 v2 :
     head_step (Pair (Val v1) (Val v2)) (Val $ PairV v1 v2)
  (* InjL. *)
  | InjLS v :
     head_step (InjL $ Val v) (Val $ InjLV v)
  (* InjR. *)
  | InjRS v :
     head_step (InjR $ Val v) (Val $ InjRV v)
  (* Beta reduction. *)
  | BetaS f x e1 v2 e' :
     e' = subst' x v2 (subst' f (RecV f x e1) e1) →
       head_step (App (Val $ RecV f x e1) (Val v2)) e'
  (* Invoking a continuation. *)
  | ContS k w e' :
       e' = fill k (Val w) →
         head_step (App (Val (ContV k)) (Val w))
                 e'
  (* UnOp. *)
  | UnOpS op v v' :
     un_op_eval op v = Some v' →
       head_step (UnOp op (Val v)) (Val v')
  (* BinOp. *)
  | BinOpS op v1 v2 v' :
     bin_op_eval op v1 v2 = Some v' →
       head_step (BinOp op (Val v1) (Val v2)) (Val v')
  (* If. *)
  | IfTrueS e1 e2 :
     head_step (If (Val $ LitV $ LitBool true) e1 e2) e1
  | IfFalseS e1 e2 :
     head_step (If (Val $ LitV $ LitBool false) e1 e2) e2
  (* Fst. *)
  | FstS v1 v2 :
     head_step (Fst (Val $ PairV v1 v2)) (Val v1)
  (* Snd. *)
  | SndS v1 v2 :
     head_step (Snd (Val $ PairV v1 v2)) (Val v2)
  (* Case. *)
  | CaseLS v e1 e2 :
     head_step (Case (Val $ InjLV v) e1 e2) (App e1 (Val v))
  | CaseRS v e1 e2 :
     head_step (Case (Val $ InjRV v) e1 e2) (App e2 (Val v))
  (* Do. *)
  | DoS v :
     head_step (Do (Val v)) (Eff v [])
  (* Label. *)
  | LabelS z :
     head_step (Label (Val $ LitV $ LitInt z)) (Val $ LitV $ LitUnit)
  (* TryWith. *)
  | TryWithEffS v k e2 e3 :
       head_step (TryWith (Eff v k) e2 e3)
            (App (App e2 (Val v)) (Val (ContV k)))
  (* TryWithRet. *)
  | TryWithRetS v e2 e3 :
     head_step (TryWith (Val v) e2 e3) (App e3 (Val v))
  (* AppLCtx. *)
  | AppLEffS v1 k v2 :
     head_step (App (Eff v1 k) (Val v2))
            (Eff v1 ((AppLCtx v2) :: k))
  (* AppRCtx. *)
  | AppREffS e1 v1 k :
     head_step (App e1 (Eff v1 k))
            (Eff v1 ((AppRCtx e1) :: k))
  (* UnOpCtx. *)
  | UnOpEffS op v k :
     head_step (UnOp op (Eff v k))
            (Eff v ((UnOpCtx op) :: k))
  (* BinOpLCtx. *)
  | BinOpLEffS op v1 k v2 :
     head_step (BinOp op (Eff v1 k) (Val v2))
            (Eff v1 ((BinOpLCtx op v2) :: k))
  (* BinOpRCtx. *)
  | BinOpREffS op e1 v2 k :
     head_step (BinOp op e1 (Eff v2 k))
            (Eff v2 ((BinOpRCtx op e1) :: k))
  (* IfCtx. *)
  | IfEffS v k e1 e2 :
     head_step (If (Eff v k) e1 e2)
            (Eff v ((IfCtx e1 e2) :: k))
  (* PairLCtx. *)
  | PairLEffS v1 k v2 :
     head_step (Pair (Eff v1 k) (Val v2))
            (Eff v1 ((PairLCtx v2) :: k))
  (* PairRCtx. *)
  | PairREffS e1 v2 k :
     head_step (Pair e1 (Eff v2 k))
            (Eff v2 ((PairRCtx e1) :: k))
  (* FstCtx. *)
  | FstEffS v k :
     head_step (Fst (Eff v k))
            (Eff v (FstCtx :: k))
  (* SndCtx. *)
  | SndEffS v k :
     head_step (Snd (Eff v k))
            (Eff v (SndCtx :: k))
  (* InjLCtx. *)
  | InjLEffS v k :
     head_step (InjL (Eff v k))
            (Eff v (InjLCtx :: k))
  (* InjRCtx. *)
  | InjREffS v k :
     head_step (InjR (Eff v k))
            (Eff v (InjRCtx :: k))
  (* CaseCtx. *)
  | CaseEffS v k e1 e2 :
     head_step (Case (Eff v k) e1 e2)
            (Eff v ((CaseCtx e1 e2) :: k))
  (* LabelCtx *)
  | LabelEffS v k :
     head_step (Label (Eff v k))
             (Eff v (LabelCtx :: k))
  (* DoCtx. *)
  | DoEffS v k :
     head_step (Do (Eff v k))
            (Eff v (DoCtx :: k)).

(* Reduction relation. *)
(* [prim_step] is the closure of the head-reduction
   relation [head_step] over evaluation contexts. *)
Inductive prim_step (e1 : expr) (e2 : expr) : Prop :=
  | Ectx_prim_step (k : ectx) (e1' e2' : expr) :
     e1 = fill k e1' →
       e2 = fill k e2' →
         head_step e1' e2' →
           prim_step e1 e2 .


(* -------------------------------------------------------------------------- *)
(** Properties of [head_step] and [prim_step]. *)

(* Closure of [head_step] over evaluation frames. *)
Lemma Ectxi_prim_step f e1' e2' e1 e2 :
  e1 = fill_frame f e1' →
    e2 = fill_frame f e2' →
      head_step e1' e2' →
        prim_step e1 e2 .
Proof.
  intros -> -> H.
  by apply (Ectx_prim_step _ _ [f] e1' e2').
Qed.

(* Closure of [prim_step] over evaluation frames. *)
Lemma Ectxi_prim_step' f e1' e2' e1 e2 :
  e1 = fill_frame f e1' →
    e2 = fill_frame f e2' →
      prim_step e1' e2' →
        prim_step e1  e2 .
Proof.
  intros -> ->. destruct 1 as [k ea eb -> -> Hhead].
  by apply (Ectx_prim_step _ _ (f :: k) ea eb).
Qed.

(* Closure of [prim_step] over evaluation contexts. *)
Lemma Ectx_prim_step' k e1 e2 e1' e2' :
  e1 = fill k e1' →
    e2 = fill k e2' →
      prim_step e1' e2' →
        prim_step e1 e2 .
Proof.
  intros -> ->. destruct 1 as [k0 ea eb -> -> Hhead].
  apply (Ectx_prim_step _ _ (k ++ k0) ea eb); eauto;
  by rewrite fill_app.
Qed.

(* If [e1] makes a head step to a value, then any head step
   from [e1] must necessarily be to a value. *)
Lemma head_step_to_val e1 e2 e2' :
  head_step e1 e2 →
    head_step e1 e2' →
      is_Some (to_val e2) →
        is_Some (to_val e2').
Proof. destruct 1; inversion 1; try naive_solver. Qed.

(* If [e1] can perform one step, then [e1] is not a value. *)
Lemma val_head_stuck e1 e2 : head_step e1 e2 → to_val e1 = None.
Proof. destruct 1; eauto. Qed.

Lemma Ectxi_prim_step_inv f e e₂ :
  to_val e = None →
    to_eff e = None →
      prim_step (fill_frame f e) e₂ →
        ∃ e', prim_step e e' ∧ e₂ = fill_frame f e'.
Proof.
  intros ?? Hstep.
  destruct Hstep as [k e1' e2' Heq1 Heq2 Hhead]. destruct k as [|f' k].
  - simpl in Heq1, Heq2, Hhead; simplify_eq.
    revert Hhead.
    induction f; intros Hhead; inversion Hhead; try naive_solver.
  - simpl in Heq1, Heq2; simplify_eq.
    assert (e = fill k e1' ∧ f = f') as [-> ->].
    { assert (∀ v, (e1' = Val v → False)).
      { intros v ->; by specialize (val_head_stuck _ _ Hhead). }
      revert f' Heq1.
      induction f; intros f' Heq1; destruct f'; try naive_solver;
      try (simpl in Hhead; simplify_eq;
           by destruct k as [|f K]; try destruct f, K; try naive_solver).
    }
    exists (fill k e2'). split; [|done].
    by apply (Ectx_prim_step _ _ k e1' e2').
Qed.

Lemma Ectx_prim_step_inv k e e₂ :
  to_val e = None →
    to_eff e = None →
      prim_step (fill k e) e₂ →
        ∃ e', prim_step e e' ∧ e₂ = fill k e'.
Proof.
  intros Heqval Heqeff. revert e₂. induction k as [|f k IHk]; intro e₂.
  - simpl. intros Hstep. exists e₂. by split.
  - simpl. intros Hstep.
    destruct (Ectxi_prim_step_inv f _ _ (fill_not_val k _ Heqval)
                                        (fill_not_eff k _ Heqeff) Hstep)
      as [e' [He' ->]].
    destruct (IHk _ He') as [e'' [He'' ->]].
    by exists e''.
Qed.

(* If the first redex is a label, then the label must be in set L *)
Fixpoint label_permitted (e : expr) (L : coPset) :=
  match e with
  | Label (Val (LitV (LitInt z))) => bool_decide ((0 < z)%Z ∧ Z.to_pos z ∈ L)
  | Do e | TryWith e _ _ | App e (Val _) | App _ e | UnOp _ e
  | BinOp _ e (Val _) | BinOp _ _ e | If e _ _ | Pair e (Val _)
  | Pair _ e | Fst e | Snd e | InjL e | InjR e | Case e _ _
  | Label e =>
    label_permitted e L
  | _ => true
  end.

Definition restricted_prim_step L e1 e2 :=
  prim_step e1 e2 ∧ label_permitted e1 L.

Lemma label_permitted_weaken e L1 L2 :
  L1 ⊆ L2 →
  label_permitted e L1 →
  label_permitted e L2.
Proof.
  intros Hsubset Hlp.
  induction e; simpl; auto.
  all: case_match; auto.
  case_match; auto.
  case_match; auto.
  set_solver.
Qed.

Lemma label_permitted_fill_frame f e L :
  to_val e = None →
  label_permitted (fill_frame f e) L = label_permitted e L.
Proof.
  intros Hnv.
  destruct f; simpl; auto.
  all: case_match; auto; simplify_eq.
Qed.

Lemma label_permitted_fill K e L :
  to_val e = None →
  label_permitted (fill K e) L = label_permitted e L.
Proof.
  intros Hnv.
  induction K as [|f K IH]; simpl; first done.
  rewrite label_permitted_fill_frame; first auto.
  by apply fill_not_val.
Qed.
