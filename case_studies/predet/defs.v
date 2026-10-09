(* predet/defs.v — model soundness via *structural* translation. *)
(* This file is part of Ficus.

   Copyright (C) 2026 Zichen Zhang, Simon Oddershede Gregersen,
   and Joseph Tassarotti
   SPDX-License-Identifier: BSD-3-Clause OR LGPL-3.0-or-later *)

(* The Ficus user program performs the [do:]-effects
   [nondet.Pick]/[primproph.Observe] (NOT the Ficus primitives), so [translate]
   is a pure structural homomorphism onto PureFicus over the shared fragment.
   The primitives [Pick]/[Observe] are forbidden in user code by [wf] and appear
   only inside the run-handlers ([Hctx_F]). The handler contexts:

     Hctx_F   e := ficus.primproph_run    (λ_. ficus.nondet_run    (λ_. e))
     Hctx_P b e := pureficus.primproph_run(λ_. pureficus.nondet_run(λ_. e) (enc b))

   Since user code and all user handlers are shared-fragment, they bisimulate for
   free; only the two run-handlers (primitive Pick/Observe vs entropy/Label)
   differ. *)

From stdpp Require Import binders strings.
From ficus.language Require syntax semantics.
From pureficus.language Require syntax semantics.
From ficus.language.effects.impl Require nondet_run primproph_run.
From pureficus.language.effects.impl Require nondet_run primproph_run.

(* [F]/[P] : source (Ficus) / target (PureFicus) syntax; [FS]/[PS] : semantics. *)
Module F := ficus.language.syntax.
Module P := pureficus.language.syntax.
Module FS := ficus.language.semantics.
Module PS := pureficus.language.semantics.
(* Run-handler modules (both languages share the short names, so we alias). *)
Module FNR := ficus.language.effects.impl.nondet_run.
Module FPR := ficus.language.effects.impl.primproph_run.
Module PNR := pureficus.language.effects.impl.nondet_run.
Module PPR := pureficus.language.effects.impl.primproph_run.

(* ========================================================================== *)
(** * Base-type conversions. *)

Definition tr_base_lit (l : F.base_lit) : P.base_lit :=
  match l with
  | F.LitInt n  => P.LitInt n
  | F.LitBool b => P.LitBool b
  | F.LitUnit   => P.LitUnit
  end.

Definition tr_un_op (op : F.un_op) : P.un_op :=
  match op with
  | F.NegOp     => P.NegOp
  | F.MinusUnOp => P.MinusUnOp
  end.

Definition tr_bin_op (op : F.bin_op) : P.bin_op :=
  match op with
  | F.PlusOp   => P.PlusOp   | F.MinusOp  => P.MinusOp  | F.MultOp => P.MultOp
  | F.QuotOp   => P.QuotOp   | F.RemOp    => P.RemOp    | F.AndOp  => P.AndOp
  | F.OrOp     => P.OrOp     | F.XorOp    => P.XorOp    | F.ShiftLOp => P.ShiftLOp
  | F.ShiftROp => P.ShiftROp | F.LeOp     => P.LeOp     | F.LtOp => P.LtOp
  | F.EqOp     => P.EqOp
  end.

(* ========================================================================== *)
(** * Translation (structural homomorphism). *)

(* Homomorphic on every shared constructor. The Ficus-only primitives [Pick] and
   [Observe] map to dummies — they are forbidden by [wf], so these images are
   never reached on well-formed programs. *)

Section translate_def.
  (* Expressions. *)
  Definition tr_Val_case (v : F.val) v' : P.expr := P.Val v'.
  Definition tr_Do_case (e : F.expr) e' : P.expr := P.Do e'.
  Definition tr_Eff_case (v : F.val) (k : F.ectx) v' k' : P.expr := P.Eff v' k'.
  Definition tr_TryWith_case (e1 e2 e3 : F.expr) e1' e2' e3' : P.expr :=
    P.TryWith e1' e2' e3'.
  Definition tr_Var_case (x : string) : P.expr := P.Var x.
  Definition tr_Rec_case (f x : binder) (e : F.expr) e' : P.expr := P.Rec f x e'.
  Definition tr_App_case (e1 e2 : F.expr) e1' e2' : P.expr := P.App e1' e2'.
  Definition tr_UnOp_case (op : F.un_op) (e : F.expr) e' : P.expr :=
    P.UnOp (tr_un_op op) e'.
  Definition tr_BinOp_case (op : F.bin_op) (e1 e2 : F.expr) e1' e2' : P.expr :=
    P.BinOp (tr_bin_op op) e1' e2'.
  Definition tr_If_case (e0 e1 e2 : F.expr) e0' e1' e2' : P.expr := P.If e0' e1' e2'.
  Definition tr_Pair_case (e1 e2 : F.expr) e1' e2' : P.expr := P.Pair e1' e2'.
  Definition tr_Fst_case (e : F.expr) e' : P.expr := P.Fst e'.
  Definition tr_Snd_case (e : F.expr) e' : P.expr := P.Snd e'.
  Definition tr_InjL_case (e : F.expr) e' : P.expr := P.InjL e'.
  Definition tr_InjR_case (e : F.expr) e' : P.expr := P.InjR e'.
  Definition tr_Case_case (e0 e1 e2 : F.expr) e0' e1' e2' : P.expr := P.Case e0' e1' e2'.
  Definition tr_Pick_case : P.expr := P.Val (P.LitV P.LitUnit).            (* dummy *)
  Definition tr_Observe_case (e : F.expr) e' : P.expr := P.Do e'.  (* dummy, matches ObserveCtx↦DoCtx *)

  (* Values. *)
  Definition tr_LitV_case (l : F.base_lit) : P.val := P.LitV (tr_base_lit l).
  Definition tr_RecV_case (f x : binder) (e : F.expr) e' : P.val := P.RecV f x e'.
  Definition tr_PairV_case (v1 v2 : F.val) v1' v2' : P.val := P.PairV v1' v2'.
  Definition tr_InjLV_case (v : F.val) v' : P.val := P.InjLV v'.
  Definition tr_InjRV_case (v : F.val) v' : P.val := P.InjRV v'.
  Definition tr_ContV_case (k : F.ectx) k' : P.val := P.ContV k'.

  (* Frames. *)
  Definition tr_AppLCtx_case (v2 : F.val) v2' : P.frame := P.AppLCtx v2'.
  Definition tr_AppRCtx_case (e1 : F.expr) e1' : P.frame := P.AppRCtx e1'.
  Definition tr_DoCtx_case : P.frame := P.DoCtx.
  Definition tr_TryWithCtx_case (e2 e3 : F.expr) e2' e3' : P.frame := P.TryWithCtx e2' e3'.
  Definition tr_UnOpCtx_case (op : F.un_op) : P.frame := P.UnOpCtx (tr_un_op op).
  Definition tr_BinOpLCtx_case (op : F.bin_op) (v2 : F.val) v2' : P.frame :=
    P.BinOpLCtx (tr_bin_op op) v2'.
  Definition tr_BinOpRCtx_case (op : F.bin_op) (e1 : F.expr) e1' : P.frame :=
    P.BinOpRCtx (tr_bin_op op) e1'.
  Definition tr_IfCtx_case (e1 e2 : F.expr) e1' e2' : P.frame := P.IfCtx e1' e2'.
  Definition tr_PairLCtx_case (v2 : F.val) v2' : P.frame := P.PairLCtx v2'.
  Definition tr_PairRCtx_case (e1 : F.expr) e1' : P.frame := P.PairRCtx e1'.
  Definition tr_FstCtx_case : P.frame := P.FstCtx.
  Definition tr_SndCtx_case : P.frame := P.SndCtx.
  Definition tr_InjLCtx_case : P.frame := P.InjLCtx.
  Definition tr_InjRCtx_case : P.frame := P.InjRCtx.
  Definition tr_CaseCtx_case (e1 e2 : F.expr) e1' e2' : P.frame := P.CaseCtx e1' e2'.
  Definition tr_ObserveCtx_case : P.frame := P.DoCtx.                      (* dummy *)

  (* Evaluation contexts. *)
  Definition tr_EmptyCtx_case : P.ectx := [].
  Definition tr_ConsCtx_case (f : F.frame) (k : F.ectx) f' k' : P.ectx := f' :: k'.
End translate_def.

Definition translate : F.expr → P.expr :=
  F.expr_ind' (λ _, P.expr) (λ _, P.val) (λ _, P.frame) (λ _, P.ectx)
    tr_Val_case tr_Do_case tr_Eff_case tr_TryWith_case tr_Var_case tr_Rec_case
    tr_App_case tr_UnOp_case tr_BinOp_case tr_If_case tr_Pair_case tr_Fst_case
    tr_Snd_case tr_InjL_case tr_InjR_case tr_Case_case tr_Pick_case
    tr_Observe_case tr_LitV_case tr_RecV_case tr_PairV_case tr_InjLV_case
    tr_InjRV_case tr_ContV_case tr_AppLCtx_case tr_AppRCtx_case tr_DoCtx_case
    tr_TryWithCtx_case tr_UnOpCtx_case tr_BinOpLCtx_case tr_BinOpRCtx_case
    tr_IfCtx_case tr_PairLCtx_case tr_PairRCtx_case tr_FstCtx_case tr_SndCtx_case
    tr_InjLCtx_case tr_InjRCtx_case tr_CaseCtx_case tr_ObserveCtx_case
    tr_EmptyCtx_case tr_ConsCtx_case.

Definition translateV : F.val → P.val :=
  F.val_ind' (λ _, P.expr) (λ _, P.val) (λ _, P.frame) (λ _, P.ectx)
    tr_Val_case tr_Do_case tr_Eff_case tr_TryWith_case tr_Var_case tr_Rec_case
    tr_App_case tr_UnOp_case tr_BinOp_case tr_If_case tr_Pair_case tr_Fst_case
    tr_Snd_case tr_InjL_case tr_InjR_case tr_Case_case tr_Pick_case
    tr_Observe_case tr_LitV_case tr_RecV_case tr_PairV_case tr_InjLV_case
    tr_InjRV_case tr_ContV_case tr_AppLCtx_case tr_AppRCtx_case tr_DoCtx_case
    tr_TryWithCtx_case tr_UnOpCtx_case tr_BinOpLCtx_case tr_BinOpRCtx_case
    tr_IfCtx_case tr_PairLCtx_case tr_PairRCtx_case tr_FstCtx_case tr_SndCtx_case
    tr_InjLCtx_case tr_InjRCtx_case tr_CaseCtx_case tr_ObserveCtx_case
    tr_EmptyCtx_case tr_ConsCtx_case.

Definition translateF : F.frame → P.frame :=
  F.frame_ind' (λ _, P.expr) (λ _, P.val) (λ _, P.frame) (λ _, P.ectx)
    tr_Val_case tr_Do_case tr_Eff_case tr_TryWith_case tr_Var_case tr_Rec_case
    tr_App_case tr_UnOp_case tr_BinOp_case tr_If_case tr_Pair_case tr_Fst_case
    tr_Snd_case tr_InjL_case tr_InjR_case tr_Case_case tr_Pick_case
    tr_Observe_case tr_LitV_case tr_RecV_case tr_PairV_case tr_InjLV_case
    tr_InjRV_case tr_ContV_case tr_AppLCtx_case tr_AppRCtx_case tr_DoCtx_case
    tr_TryWithCtx_case tr_UnOpCtx_case tr_BinOpLCtx_case tr_BinOpRCtx_case
    tr_IfCtx_case tr_PairLCtx_case tr_PairRCtx_case tr_FstCtx_case tr_SndCtx_case
    tr_InjLCtx_case tr_InjRCtx_case tr_CaseCtx_case tr_ObserveCtx_case
    tr_EmptyCtx_case tr_ConsCtx_case.

Definition translateK : F.ectx → P.ectx :=
  F.ectx_ind' (λ _, P.expr) (λ _, P.val) (λ _, P.frame) (λ _, P.ectx)
    tr_Val_case tr_Do_case tr_Eff_case tr_TryWith_case tr_Var_case tr_Rec_case
    tr_App_case tr_UnOp_case tr_BinOp_case tr_If_case tr_Pair_case tr_Fst_case
    tr_Snd_case tr_InjL_case tr_InjR_case tr_Case_case tr_Pick_case
    tr_Observe_case tr_LitV_case tr_RecV_case tr_PairV_case tr_InjLV_case
    tr_InjRV_case tr_ContV_case tr_AppLCtx_case tr_AppRCtx_case tr_DoCtx_case
    tr_TryWithCtx_case tr_UnOpCtx_case tr_BinOpLCtx_case tr_BinOpRCtx_case
    tr_IfCtx_case tr_PairLCtx_case tr_PairRCtx_case tr_FstCtx_case tr_SndCtx_case
    tr_InjLCtx_case tr_InjRCtx_case tr_CaseCtx_case tr_ObserveCtx_case
    tr_EmptyCtx_case tr_ConsCtx_case.

(* ========================================================================== *)
(** * Well-formedness: no primitive [Pick]/[Observe]. *)

Section wf_def.
  (* Expressions. *)
  Definition wf_Val_case (v : F.val) (wv : Prop) : Prop := wv.
  Definition wf_Do_case (e : F.expr) (we : Prop) : Prop := we.
  Definition wf_Eff_case (v : F.val) (k : F.ectx) (wv wk : Prop) : Prop := wv ∧ wk.
  Definition wf_TryWith_case (e1 e2 e3 : F.expr) (w1 w2 w3 : Prop) : Prop :=
    w1 ∧ w2 ∧ w3.
  Definition wf_Var_case (x : string) : Prop := True.
  Definition wf_Rec_case (f x : binder) (e : F.expr) (we : Prop) : Prop := we.
  Definition wf_App_case (e1 e2 : F.expr) (w1 w2 : Prop) : Prop := w1 ∧ w2.
  Definition wf_UnOp_case (op : F.un_op) (e : F.expr) (we : Prop) : Prop := we.
  Definition wf_BinOp_case (op : F.bin_op) (e1 e2 : F.expr) (w1 w2 : Prop) : Prop :=
    w1 ∧ w2.
  Definition wf_If_case (e0 e1 e2 : F.expr) (w0 w1 w2 : Prop) : Prop :=
    w0 ∧ w1 ∧ w2.
  Definition wf_Pair_case (e1 e2 : F.expr) (w1 w2 : Prop) : Prop := w1 ∧ w2.
  Definition wf_Fst_case (e : F.expr) (we : Prop) : Prop := we.
  Definition wf_Snd_case (e : F.expr) (we : Prop) : Prop := we.
  Definition wf_InjL_case (e : F.expr) (we : Prop) : Prop := we.
  Definition wf_InjR_case (e : F.expr) (we : Prop) : Prop := we.
  Definition wf_Case_case (e0 e1 e2 : F.expr) (w0 w1 w2 : Prop) : Prop :=
    w0 ∧ w1 ∧ w2.
  Definition wf_Pick_case : Prop := False.                          (* primitive forbidden *)
  Definition wf_Observe_case (e : F.expr) (we : Prop) : Prop := False. (* primitive forbidden *)

  (* Values. *)
  Definition wf_LitV_case (l : F.base_lit) : Prop := True.
  Definition wf_RecV_case (f x : binder) (e : F.expr) (we : Prop) : Prop := we.
  Definition wf_PairV_case (v1 v2 : F.val) (w1 w2 : Prop) : Prop := w1 ∧ w2.
  Definition wf_InjLV_case (v : F.val) (wv : Prop) : Prop := wv.
  Definition wf_InjRV_case (v : F.val) (wv : Prop) : Prop := wv.
  Definition wf_ContV_case (k : F.ectx) (wk : Prop) : Prop := wk.

  (* Frames. *)
  Definition wf_AppLCtx_case (v2 : F.val) (wv2 : Prop) : Prop := wv2.
  Definition wf_AppRCtx_case (e1 : F.expr) (we1 : Prop) : Prop := we1.
  Definition wf_DoCtx_case : Prop := True.
  Definition wf_TryWithCtx_case (e2 e3 : F.expr) (w2 w3 : Prop) : Prop := w2 ∧ w3.
  Definition wf_UnOpCtx_case (op : F.un_op) : Prop := True.
  Definition wf_BinOpLCtx_case (op : F.bin_op) (v2 : F.val) (wv2 : Prop) : Prop := wv2.
  Definition wf_BinOpRCtx_case (op : F.bin_op) (e1 : F.expr) (we1 : Prop) : Prop := we1.
  Definition wf_IfCtx_case (e1 e2 : F.expr) (w1 w2 : Prop) : Prop := w1 ∧ w2.
  Definition wf_PairLCtx_case (v2 : F.val) (wv2 : Prop) : Prop := wv2.
  Definition wf_PairRCtx_case (e1 : F.expr) (we1 : Prop) : Prop := we1.
  Definition wf_FstCtx_case : Prop := True.
  Definition wf_SndCtx_case : Prop := True.
  Definition wf_InjLCtx_case : Prop := True.
  Definition wf_InjRCtx_case : Prop := True.
  Definition wf_CaseCtx_case (e1 e2 : F.expr) (w1 w2 : Prop) : Prop := w1 ∧ w2.
  Definition wf_ObserveCtx_case : Prop := False.                    (* primitive forbidden *)

  (* Evaluation contexts. *)
  Definition wf_EmptyCtx_case : Prop := True.
  Definition wf_ConsCtx_case (f : F.frame) (k : F.ectx) (wf wk : Prop) : Prop :=
    wf ∧ wk.
End wf_def.

Definition wf : F.expr → Prop :=
  F.expr_ind' (λ _, Prop) (λ _, Prop) (λ _, Prop) (λ _, Prop)
    wf_Val_case wf_Do_case wf_Eff_case wf_TryWith_case wf_Var_case wf_Rec_case
    wf_App_case wf_UnOp_case wf_BinOp_case wf_If_case wf_Pair_case wf_Fst_case
    wf_Snd_case wf_InjL_case wf_InjR_case wf_Case_case wf_Pick_case
    wf_Observe_case wf_LitV_case wf_RecV_case wf_PairV_case wf_InjLV_case
    wf_InjRV_case wf_ContV_case wf_AppLCtx_case wf_AppRCtx_case wf_DoCtx_case
    wf_TryWithCtx_case wf_UnOpCtx_case wf_BinOpLCtx_case wf_BinOpRCtx_case
    wf_IfCtx_case wf_PairLCtx_case wf_PairRCtx_case wf_FstCtx_case wf_SndCtx_case
    wf_InjLCtx_case wf_InjRCtx_case wf_CaseCtx_case wf_ObserveCtx_case
    wf_EmptyCtx_case wf_ConsCtx_case.

Definition wfV : F.val → Prop :=
  F.val_ind' (λ _, Prop) (λ _, Prop) (λ _, Prop) (λ _, Prop)
    wf_Val_case wf_Do_case wf_Eff_case wf_TryWith_case wf_Var_case wf_Rec_case
    wf_App_case wf_UnOp_case wf_BinOp_case wf_If_case wf_Pair_case wf_Fst_case
    wf_Snd_case wf_InjL_case wf_InjR_case wf_Case_case wf_Pick_case
    wf_Observe_case wf_LitV_case wf_RecV_case wf_PairV_case wf_InjLV_case
    wf_InjRV_case wf_ContV_case wf_AppLCtx_case wf_AppRCtx_case wf_DoCtx_case
    wf_TryWithCtx_case wf_UnOpCtx_case wf_BinOpLCtx_case wf_BinOpRCtx_case
    wf_IfCtx_case wf_PairLCtx_case wf_PairRCtx_case wf_FstCtx_case wf_SndCtx_case
    wf_InjLCtx_case wf_InjRCtx_case wf_CaseCtx_case wf_ObserveCtx_case
    wf_EmptyCtx_case wf_ConsCtx_case.

Definition wfF : F.frame → Prop :=
  F.frame_ind' (λ _, Prop) (λ _, Prop) (λ _, Prop) (λ _, Prop)
    wf_Val_case wf_Do_case wf_Eff_case wf_TryWith_case wf_Var_case wf_Rec_case
    wf_App_case wf_UnOp_case wf_BinOp_case wf_If_case wf_Pair_case wf_Fst_case
    wf_Snd_case wf_InjL_case wf_InjR_case wf_Case_case wf_Pick_case
    wf_Observe_case wf_LitV_case wf_RecV_case wf_PairV_case wf_InjLV_case
    wf_InjRV_case wf_ContV_case wf_AppLCtx_case wf_AppRCtx_case wf_DoCtx_case
    wf_TryWithCtx_case wf_UnOpCtx_case wf_BinOpLCtx_case wf_BinOpRCtx_case
    wf_IfCtx_case wf_PairLCtx_case wf_PairRCtx_case wf_FstCtx_case wf_SndCtx_case
    wf_InjLCtx_case wf_InjRCtx_case wf_CaseCtx_case wf_ObserveCtx_case
    wf_EmptyCtx_case wf_ConsCtx_case.

Definition wfK : F.ectx → Prop :=
  F.ectx_ind' (λ _, Prop) (λ _, Prop) (λ _, Prop) (λ _, Prop)
    wf_Val_case wf_Do_case wf_Eff_case wf_TryWith_case wf_Var_case wf_Rec_case
    wf_App_case wf_UnOp_case wf_BinOp_case wf_If_case wf_Pair_case wf_Fst_case
    wf_Snd_case wf_InjL_case wf_InjR_case wf_Case_case wf_Pick_case
    wf_Observe_case wf_LitV_case wf_RecV_case wf_PairV_case wf_InjLV_case
    wf_InjRV_case wf_ContV_case wf_AppLCtx_case wf_AppRCtx_case wf_DoCtx_case
    wf_TryWithCtx_case wf_UnOpCtx_case wf_BinOpLCtx_case wf_BinOpRCtx_case
    wf_IfCtx_case wf_PairLCtx_case wf_PairRCtx_case wf_FstCtx_case wf_SndCtx_case
    wf_InjLCtx_case wf_InjRCtx_case wf_CaseCtx_case wf_ObserveCtx_case
    wf_EmptyCtx_case wf_ConsCtx_case.

(* ========================================================================== *)
(** * Handler contexts. *)

(* [λ:<>, e] as raw constructors (no PureFicus/Ficus notation imported). *)
Notation FLamU e := (F.Rec BAnon BAnon e) (only parsing).
Notation PLamU e := (P.Rec BAnon BAnon e) (only parsing).

Definition Hctx_F (e : F.expr) : F.expr :=
  F.App (F.Val FPR.primproph_run)
    (FLamU (F.App (F.Val FNR.nondet_run) (FLamU e))).

Definition Hctx_P (b : list bool) (e : P.expr) : P.expr :=
  P.App (P.Val PPR.primproph_run)
    (PLamU (P.App
              (P.App (P.Val PNR.nondet_run) (PLamU e))
              (P.Val (PNR.encode_entropy b)))).
