(* neutral_contexts.v *)
(* This file is originally part of Hazel (language/neutral_contexts.v), and
   it has been modified for Ficus.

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

(* This file introduces the notion of _neutral contexts_, which can be
   succinctly described as evaluation contexts without handler frames.
   This notion is useful in the statement of the [Bind Rule] of the program
   logic we shall derive for [peff_lang] in the file
   [program_logic/weakest_precondition.v].
*)

From ficus.language Require Import syntax semantics.

(* ========================================================================== *)
(** * Definition of Neutral Contexts. *)

Class NeutralFrame (f : frame) := {
  neutral_frame v k :
    head_step (fill_frame f (Eff v k)) [] (Eff v (f :: k))
}.
Class NeutralEctx (k : ectx) := { neutral_ectx : Forall NeutralFrame k }.


(* ========================================================================== *)
(** * Instances of Neutral Contexts. *)

Instance EmptyCtx_neutral : NeutralEctx [].
Proof. by constructor. Qed.
Instance ConsCtx_neutral f k :
  NeutralFrame f → NeutralEctx k → NeutralEctx (f :: k).
Proof. intros Hf Hk. constructor. by apply Forall_cons; split; [apply Hf|apply Hk]. Qed.
Instance AppCtx_neutral k1 k2 :
  NeutralEctx k1 → NeutralEctx k2 → NeutralEctx (k1 ++ k2).
Proof. intros [] []. constructor. rewrite Forall_app //. Qed.
Lemma ConsCtx_neutral_inv f k : NeutralEctx (f :: k) → NeutralEctx k.
Proof. inversion 1 as [Hnf]. by inversion Hnf. Qed.
Lemma ConsCtx_neutral_inv' f k : NeutralEctx (f :: k) → NeutralFrame f.
Proof. inversion 1 as [Hnf]. by inversion Hnf. Qed.

Instance AppLCtx_neutral v2 : NeutralFrame (AppLCtx v2).
Proof. constructor => v k. by apply AppLEffS. Qed.
Instance AppRCtx_neutral e1 : NeutralFrame (AppRCtx e1).
Proof. constructor => v k. by apply AppREffS. Qed.
Instance DoCtx_neutral : NeutralFrame DoCtx.
Proof. constructor => v k. by apply DoEffS. Qed.
Instance UnOpCtx_neutral op : NeutralFrame (UnOpCtx op).
Proof. constructor => v k. by apply UnOpEffS. Qed.
Instance BinOpLCtx_neutral op v2 : NeutralFrame (BinOpLCtx op v2).
Proof. constructor => v k. by apply BinOpLEffS. Qed.
Instance BinOpRCtx_neutral op e1 : NeutralFrame (BinOpRCtx op e1).
Proof. constructor => v k. by apply BinOpREffS. Qed.
Instance IfCtx_neutral e1 e2 : NeutralFrame (IfCtx e1 e2).
Proof. constructor => v k. by apply IfEffS. Qed.
Instance PairLCtx_neutral v2 : NeutralFrame (PairLCtx v2).
Proof. constructor => v k. by apply PairLEffS. Qed.
Instance PairRCtx_neutral e1 : NeutralFrame (PairRCtx e1).
Proof. constructor => v k. by apply PairREffS. Qed.
Instance FstCtx_neutral : NeutralFrame FstCtx.
Proof. constructor => v k. by apply FstEffS. Qed.
Instance SndCtx_neutral : NeutralFrame SndCtx.
Proof. constructor => v k. by apply SndEffS. Qed.
Instance InjLCtx_neutral : NeutralFrame InjLCtx.
Proof. constructor => v k. by apply InjLEffS. Qed.
Instance InjRCtx_neutral : NeutralFrame InjRCtx.
Proof. constructor => v k. by apply InjREffS. Qed.
Instance CaseCtx_neutral e1 e2 : NeutralFrame (CaseCtx e1 e2).
Proof. constructor => v k. by apply CaseEffS. Qed.
Instance ObserveCtx_neutral : NeutralFrame ObserveCtx.
Proof. constructor => v k. by apply ObserveEffS. Qed.

Lemma TryWithCtx_not_neutral e2 e3 : ¬ NeutralFrame (TryWithCtx e2 e3).
Proof.
  intros Hnf. cut (head_step
    (TryWith (Eff (LitV LitUnit) []) e2 e3) []
    (Eff (LitV LitUnit) [TryWithCtx e2 e3]));
  [inversion 1|apply Hnf]; done.
Qed.
