(** Compatibility lemmas for the logical relation *)
(* This file is originally part of ReLoC (typing/fundamental.v), and it has
   been modified for Ficus.

   Copyright: ReLoC developers and contributors
   Copyright (C) 2025-2026 Zichen Zhang, Simon Oddershede Gregersen,
   and Joseph Tassarotti
   SPDX-License-Identifier: BSD-3-Clause OR LGPL-3.0-or-later *)

From Autosubst Require Import Autosubst.
From iris.base_logic.lib Require Import invariants.
(* From ficus.program_logic Require Import tagged_protocols. *)
From ficus.rel_logic Require Export model_distr compatibility_distr.
From ficus.typing.system_f_distr Require Export interp.
From iris.proofmode Require Export proofmode.

Section fundamental.
  Context `{!relocGS Σ}.

  Implicit Types Δ : listO (lrelC Σ).
  Hint Resolve to_of_val : core.

  Local Ltac intro_clause := progress (iIntros (vs) "#Hvs /=").
  Local Ltac intro_clause' := progress (iIntros (?) "? /=").
  Local Ltac value_case := try intro_clause'; try sp_pures; try ewp_pures.

  Local Tactic Notation "rel_bind_ap" uconstr(e1) uconstr(e2) constr(IH) ident(v) constr(Hv):=
    sp_bind (subst_map _ e2);
    ewp_bind (subst_map _ e1);
    (iSpecialize (IH with "[$] [%] [$]"); [apply _|]);
    iApply (ewp_wand with IH);
    iIntros (v) Hv;
    sp_normalise.

  Lemma bin_log_related_var Δ Γ x τ :
    Γ !! x = Some τ →
    ⊢ {Δ;Γ} ⊨ Var x ≤log≤ Var x : τ.
  Proof.
    iIntros (Hx). intro_clause.
    rewrite (env_ltyped2_lookup _ vs x); last first.
    { rewrite lookup_fmap Hx //. }
    rewrite !lookup_fmap.
    iDestruct "Hvs" as (v1 v2 ->) "HA". simpl.
    by iApply refines_ret.
  Qed.

  Lemma bin_log_related_pair Δ Γ e1 e2 e1' e2' (τ1 τ2 : type) :
    ({Δ;Γ} ⊨ e1 ≤log≤ e1' : τ1) -∗
    ({Δ;Γ} ⊨ e2 ≤log≤ e2' : τ2) -∗
    {Δ;Γ} ⊨ Pair e1 e2 ≤log≤ Pair e1' e2' : TProd τ1 τ2.
  Proof.
    iIntros "IH1 IH2".
    intro_clause.
    iApply (refines_pair with "[IH1] [IH2]").
    - by iApply "IH1".
    - by iApply "IH2".
  Qed.

  Lemma bin_log_related_fst Δ Γ e e' τ1 τ2 :
    ({Δ;Γ} ⊨ e ≤log≤ e' : τ1 * τ2) -∗
    {Δ;Γ} ⊨ Fst e ≤log≤ Fst e' : τ1.
  Proof.
    iIntros "IH".
    intro_clause.
    iApply (refines_fst with "[IH]").
    by iApply "IH".
  Qed.

  Lemma bin_log_related_snd Δ Γ e e' τ1 τ2 :
    ({Δ;Γ} ⊨ e ≤log≤ e' : τ1 * τ2) -∗
    {Δ;Γ} ⊨ Snd e ≤log≤ Snd e' : τ2.
  Proof.
    iIntros "IH".
    intro_clause.
    iApply (refines_snd with "[IH]").
    by iApply "IH".
  Qed.

  Lemma bin_log_related_app Δ Γ e1 e2 e1' e2' τ1 τ2 :
    ({Δ;Γ} ⊨ e1 ≤log≤ e1' : τ1 → τ2) -∗
    ({Δ;Γ} ⊨ e2 ≤log≤ e2' : τ1) -∗
    {Δ;Γ} ⊨ App e1 e2 ≤log≤ App e1' e2' : τ2.
  Proof.
    iIntros "IH1 IH2".
    intro_clause.
    iApply (refines_app with "[IH1] [IH2]").
    - by iApply "IH1".
    - by iApply "IH2".
  Qed.

  Lemma bin_log_related_rec Δ (Γ : stringmap type) (f x : binder) (e e' : expr) τ1 τ2 :
    □ ({Δ;<[f:=(τ1 → τ2)%ty]>(<[x:=τ1]>Γ)} ⊨ e ≤log≤ e' : τ2) -∗
    {Δ;Γ} ⊨ Rec f x e ≤log≤ Rec f x e' : τ1 → τ2.
  Proof.
    iIntros "#Ht".
    intro_clause.
    rewrite refines_eq /refines_def.
    iIntros (K ??) "Hs".
    sp_pures. ewp_pures. iModIntro.
    iFrame. iModIntro. iLöb as "IH".
    clear.
    iIntros (v1 v2) "#Hτ1".
    rewrite {2}refines_eq /refines_def.

    iIntros (???) "Hs".
    sp_pures; ewp_pures.
    set (r := (RecV f x (subst_map (binder_delete x (binder_delete f (fst <$> vs))) e),
               RecV f x (subst_map (binder_delete x (binder_delete f (snd <$> vs))) e')) : val * val).
    set (vvs' := binder_insert f r (binder_insert x (v1,v2) vs)).
    iSpecialize ("Ht" $! vvs' with "[#]").
    { rewrite !binder_insert_fmap.
      iApply (env_ltyped2_insert with "[IH]").
      - iApply "IH".
      - iApply (env_ltyped2_insert with "Hτ1"). by iFrame. }
    unfold vvs'.
    rewrite {1}refines_eq /refines_def.

    destruct x as [|x], f as [|f];
      rewrite /= ?fmap_insert ?subst_map_insert.
    - by iApply ("Ht" with "[%] [$]").
    - by iApply ("Ht" with "[%] [$]").
    - by iApply ("Ht" with "[%] [$]").
    - destruct (decide (x = f)) as [->|]; iSimpl in "Ht".
      + rewrite !delete_insert_eq !subst_subst !delete_delete_eq.
        by iApply ("Ht" with "[%] [$]").
      + rewrite !delete_insert_ne; [|done|done].
        rewrite subst_map_insert.
        rewrite !(subst_subst_ne _ x f); [|done|done].
        rewrite !subst_map_insert.
        by iApply ("Ht" with "[%] [$]").
  Qed.

  Lemma bin_log_related_tlam Δ Γ (e e' : expr) τ :
    (∀ (A : lrel Σ),
      □ ({(A::Δ);⤉Γ} ⊨ e ≤log≤ e' : τ)) -∗
    {Δ;Γ} ⊨ (Λ: e) ≤log≤ (Λ: e') : ∀: τ.
  Proof.
    iIntros "#IH".
    intro_clause.
    iApply refines_forall.
    iModIntro. iIntros (A).
    iDestruct ("IH" $! A) as "#H1".
    iApply "H1".
    by rewrite (interp_ren A Δ Γ).
  Qed.

  Lemma bin_log_related_tapp' Δ Γ e e' τ τ' :
    ({Δ;Γ} ⊨ e ≤log≤ e' : ∀: τ) -∗
    {Δ;Γ} ⊨ (TApp e) ≤log≤ (TApp e') : τ.[τ'/].
  Proof.
    iIntros "IH". intro_clause.
    iSpecialize ("IH" with "Hvs").
    rewrite -interp_subst.
    by iDestruct (refines_tapp with "IH") as "H".
  Qed.

  Lemma bin_log_related_tapp (τi : lrel Σ) Δ Γ e e' τ :
    ({Δ;Γ} ⊨ e ≤log≤ e' : ∀: τ) -∗
    {τi::Δ;⤉Γ} ⊨ (TApp e) ≤log≤ (TApp e') : τ.
  Proof.
    iIntros "IH". intro_clause.
    rewrite interp_ren.
    iSpecialize ("IH" with "Hvs").
    by iDestruct (refines_tapp with "IH") as "H".
  Qed.

  Lemma bin_log_related_seq R Δ Γ e1 e2 e1' e2' τ1 τ2 :
    ({(R::Δ);⤉Γ} ⊨ e1 ≤log≤ e1' : τ1) -∗
    ({Δ;Γ} ⊨ e2 ≤log≤ e2' : τ2) -∗
    {Δ;Γ} ⊨ (e1;; e2) ≤log≤ (e1';; e2') : τ2.
  Proof.
    iIntros "He1 He2".
    intro_clause.
    iApply (refines_seq (interp τ1 (R::Δ)) with "[He1]").
    - iApply ("He1" with "[Hvs]").
      by rewrite interp_ren.
    - by iApply "He2".
  Qed.

  Lemma bin_log_related_seq' Δ Γ e1 e2 e1' e2' τ1 τ2 :
    ({Δ;Γ} ⊨ e1 ≤log≤ e1' : τ1) -∗
    ({Δ;Γ} ⊨ e2 ≤log≤ e2' : τ2) -∗
    {Δ;Γ} ⊨ (e1;; e2) ≤log≤ (e1';; e2') : τ2.
  Proof.
    iIntros "He1 He2".
    iApply (bin_log_related_seq lrel_true _ _ _ _ _ _ τ1.[ren (+1)] with "[He1] He2").
    intro_clause.
    rewrite interp_ren -(interp_ren_up [] Δ τ1).
    by iApply "He1".
  Qed.

  Lemma bin_log_related_injl Δ Γ e e' τ1 τ2 :
    ({Δ;Γ} ⊨ e ≤log≤ e' : τ1) -∗
    {Δ;Γ} ⊨ InjL e ≤log≤ InjL e' : τ1 + τ2.
  Proof.
    iIntros "IH".
    intro_clause.
    iApply refines_injl.
    by iApply "IH".
  Qed.

  Lemma bin_log_related_injr Δ Γ e e' τ1 τ2 :
    ({Δ;Γ} ⊨ e ≤log≤ e' : τ2) -∗
    {Δ;Γ} ⊨ InjR e ≤log≤ InjR e' : τ1 + τ2.
  Proof.
    iIntros "IH".
    intro_clause.
    iApply refines_injr.
    by iApply "IH".
  Qed.

  Lemma bin_log_related_case Δ Γ e0 e1 e2 e0' e1' e2' τ1 τ2 τ3 :
    ({Δ;Γ} ⊨ e0 ≤log≤ e0' : τ1 + τ2) -∗
    ({Δ;Γ} ⊨ e1 ≤log≤ e1' : τ1 → τ3) -∗
    ({Δ;Γ} ⊨ e2 ≤log≤ e2' : τ2 → τ3) -∗
    {Δ;Γ} ⊨ Case e0 e1 e2 ≤log≤ Case e0' e1' e2' : τ3.
  Proof.
    iIntros "IH1 IH2 IH3".
    intro_clause.
    iApply (refines_case with "[IH1] [IH2] [IH3]").
    - by iApply "IH1".
    - by iApply "IH2".
    - by iApply "IH3".
  Qed.

  Lemma bin_log_related_if Δ Γ e0 e1 e2 e0' e1' e2' τ :
    ({Δ;Γ} ⊨ e0 ≤log≤ e0' : TBool) -∗
    ({Δ;Γ} ⊨ e1 ≤log≤ e1' : τ) -∗
    ({Δ;Γ} ⊨ e2 ≤log≤ e2' : τ) -∗
    {Δ;Γ} ⊨ If e0 e1 e2 ≤log≤ If e0' e1' e2' : τ.
  Proof.
    iIntros "IH1 IH2 IH3".
    intro_clause.
    iApply (refines_if with "[IH1] [IH2] [IH3]").
    - by iApply "IH1".
    - by iApply "IH2".
    - by iApply "IH3".
  Qed.

  Lemma bin_log_related_eq Δ Γ e1 e2 e1' e2' τ :
    EqType τ →
    ({Δ;Γ} ⊨ e1 ≤log≤ e1' : τ) -∗
    ({Δ;Γ} ⊨ e2 ≤log≤ e2' : τ) -∗
    {Δ;Γ} ⊨ BinOp EqOp e1 e2 ≤log≤ BinOp EqOp e1' e2' : TBool.
  Proof.
    iIntros (Hτ) "IH1 IH2".
    intro_clause.
    rewrite /bin_log_related refines_eq /refines_def.
    iIntros (???) "Hs".
    rel_bind_ap e2 e2' "IH2" v2 "(%v2' & Hs & IH2)".
    rel_bind_ap e1 e1' "IH1" v1 "(%v1' & Hs & IH1)".
    iDestruct (eq_type_sound with "IH1") as "->"; [done|].
    iDestruct (eq_type_sound with "IH2") as "->"; [done|].
    sp_pures.
    ewp_pures.
    iFrame.
    case_bool_decide; simplify_eq; naive_solver.
  Qed.

  Lemma bin_log_related_nat_binop Δ Γ op e1 e2 e1' e2' τ :
    binop_nat_res_type op = Some τ →
    ({Δ;Γ} ⊨ e1 ≤log≤ e1' : TNat) -∗
    ({Δ;Γ} ⊨ e2 ≤log≤ e2' : TNat) -∗
    {Δ;Γ} ⊨ BinOp op e1 e2 ≤log≤ BinOp op e1' e2' : τ.
  Proof.
    iIntros (Hopτ) "IH1 IH2".
    intro_clause.
    rewrite /bin_log_related refines_eq /refines_def.
    iIntros (???) "Hs".
    rel_bind_ap e2 e2' "IH2" v2 "(%v2' & Hs & IH2)".
    rel_bind_ap e1 e1' "IH1" v1 "(%v1' & Hs & IH1)".
    iDestruct "IH1" as (n) "[% %]"; simplify_eq/=.
    iDestruct "IH2" as (n') "[% %]"; simplify_eq/=.
    destruct (binop_nat_typed_safe op n n' _ Hopτ) as [v' Hopv'].
    sp_pures. ewp_pures; [done|]. iFrame.
    destruct op; inversion Hopv'; simplify_eq/=; try case_match; eauto.
  Qed.

  Lemma bin_log_related_bool_binop Δ Γ op e1 e2 e1' e2' τ :
    binop_bool_res_type op = Some τ →
    ({Δ;Γ} ⊨ e1 ≤log≤ e1' : TBool) -∗
    ({Δ;Γ} ⊨ e2 ≤log≤ e2' : TBool) -∗
    {Δ;Γ} ⊨ BinOp op e1 e2 ≤log≤ BinOp op e1' e2' : τ.
  Proof.
    iIntros (Hopτ) "IH1 IH2".
    intro_clause.
    rewrite /bin_log_related refines_eq /refines_def.
    iIntros (???) "Hs".
    rel_bind_ap e2 e2' "IH2" v2 "(%v2' & Hs & IH2)".
    rel_bind_ap e1 e1' "IH1" v1 "(%v1' & Hs & IH1)".
    iDestruct "IH1" as (n) "[% %]"; simplify_eq/=.
    iDestruct "IH2" as (n') "[% %]"; simplify_eq/=.
    destruct (binop_bool_typed_safe op n n' _ Hopτ) as [v' Hopv'].
    sp_pures. ewp_pures; [done|]. iFrame.
    destruct op; inversion Hopv'; simplify_eq/=; eauto.
  Qed.

  Lemma bin_log_related_nat_unop Δ Γ op e e' τ :
    unop_nat_res_type op = Some τ →
    ({Δ;Γ} ⊨ e ≤log≤ e' : TNat) -∗
    {Δ;Γ} ⊨ UnOp op e ≤log≤ UnOp op e' : τ.
  Proof.
    iIntros (Hopτ) "IH".
    intro_clause.
    rewrite /bin_log_related refines_eq /refines_def.
    iIntros (???) "Hs".
    rel_bind_ap e e' "IH" v "(%v' & Hs & IH)".
    iDestruct "IH" as (n) "[% %]"; simplify_eq/=.
    destruct (unop_nat_typed_safe op n _ Hopτ) as [v' Hopv'].
    sp_pures. ewp_pures; [done|]. iFrame.
    destruct op; inversion Hopv'; simplify_eq/=; try case_match; eauto.
  Qed.

  Lemma bin_log_related_bool_unop Δ Γ op e e' τ :
    unop_bool_res_type op = Some τ →
    ({Δ;Γ} ⊨ e ≤log≤ e' : TBool) -∗
    {Δ;Γ} ⊨ UnOp op e ≤log≤ UnOp op e' : τ.
  Proof.
    iIntros (Hopτ) "IH".
    intro_clause.
    rewrite /bin_log_related refines_eq /refines_def.
    iIntros (???) "Hs".
    rel_bind_ap e e' "IH" v "(%v' & Hs & IH)".
    iDestruct "IH" as (n) "[% %]"; simplify_eq/=.
    destruct (unop_bool_typed_safe op n _ Hopτ) as [v' Hopv'].
    sp_pures. ewp_pures; [done|]. iFrame.
    destruct op; inversion Hopv'; simplify_eq/=; try case_match; eauto.
  Qed.

  Lemma bin_log_related_unfold Δ Γ e e' τ :
    ({Δ;Γ} ⊨ e ≤log≤ e' : μ: τ) -∗
    {Δ;Γ} ⊨ rec_unfold e ≤log≤ rec_unfold e' : τ.[(TRec τ)/].
  Proof.
    iIntros "IH".
    intro_clause.
    rewrite -interp_subst.
    iApply (refines_unfold _ _ (λne A, interp τ (A::Δ))).
    by iApply "IH".
  Qed.

  Lemma bin_log_related_fold Δ Γ e e' τ :
    ({Δ;Γ} ⊨ e ≤log≤ e' : τ.[(TRec τ)/]) -∗
    {Δ;Γ} ⊨ e ≤log≤ e' : μ: τ.
  Proof.
    iIntros "IH".
    intro_clause.
    iApply (refines_fold _ _ (λne A, interp τ (A::Δ))).
    simpl.
    change (lrel_rec _) with (interp (TRec τ) Δ).
    rewrite interp_subst.
    by iApply "IH".
  Qed.

  Lemma bin_log_related_pack' Δ Γ e e' (τ τ' : type) :
    ({Δ;Γ} ⊨ e ≤log≤ e' : τ.[τ'/]) -∗
    {Δ;Γ} ⊨ e ≤log≤ e' : ∃: τ.
  Proof.
    iIntros "IH".
    intro_clause.
    iApply refines_pack.
    iSpecialize ("IH" with "Hvs").
    by rewrite -interp_subst.
  Qed.

  Lemma bin_log_related_pack (τi : lrel Σ) Δ Γ e e' τ :
    ({τi::Δ;⤉Γ} ⊨ e ≤log≤ e' : τ) -∗
    {Δ;Γ} ⊨ e ≤log≤ e' : ∃: τ.
  Proof.
    iIntros "IH".
    intro_clause.
    iApply refines_pack.
    iApply ("IH" with "[Hvs]").
    by rewrite interp_ren.
  Qed.

  Lemma bin_log_related_unpack Δ Γ x e1 e1' e2 e2' τ τ2 :
    ({Δ;Γ} ⊨ e1 ≤log≤ e1' : ∃: τ) -∗
    (∀ τi : lrel Σ,
      {τi::Δ;<[x:=τ]>(⤉Γ)} ⊨
        e2 ≤log≤ e2' : (Autosubst_Classes.subst (ren (+1)) τ2)) -∗
    {Δ;Γ} ⊨ (unpack: x := e1 in e2) ≤log≤ (unpack: x := e1' in e2') : τ2.
  Proof.
    iIntros "IH1 IH2".
    intro_clause.
    rewrite /bin_log_related refines_eq /refines_def.
    iIntros (???) "Hs".
    sp_pures. ewp_pures.
    rel_bind_ap e1 e1' "IH1" v "(%v' & Hs & IH1)".
    iDestruct "IH1" as (A) "#IH".
    rewrite /unpack.
    sp_pures. ewp_pures.
    iSpecialize ("IH2" $! A (binder_insert x (v,v') vs) with "[Hvs]").
    { rewrite -(interp_ren A).
      rewrite binder_insert_fmap.
      iApply (env_ltyped2_insert with "IH Hvs"). }
    rewrite !binder_insert_fmap !subst_map_binder_insert /=.
    iSpecialize ("IH2" with "[//] Hs").
    iApply (ewp_mono with "IH2").
    iIntros (w) "(%w' & Hs & HA)".
    iFrame.
    rewrite (interp_ren_up [] Δ τ2 A). eauto.
  Qed.

  Lemma bin_log_related_start_node Δ Γ e e' :
    ({Δ;Γ} ⊨ e ≤log≤ e' : ()) -∗
    {Δ;Γ} ⊨ StartNode e ≤log≤ StartNode e' : ().
  Proof.
    iIntros "IH".
    intro_clause.
    iApply refines_start_node.
    by iApply "IH".
  Qed.

  Lemma bin_log_related_send Δ Γ e0 e0' e1 e1' e2 e2' :
    ({Δ;Γ} ⊨ e0 ≤log≤ e0' : TAddr) -∗
    ({Δ;Γ} ⊨ e1 ≤log≤ e1' : TAddr) -∗
    ({Δ;Γ} ⊨ e2 ≤log≤ e2' : TNat) -∗
    ({Δ;Γ} ⊨ Send e0 e1 e2 ≤log≤ Send e0' e1' e2' : ()).
  Proof.
    iIntros "IH0 IH1 IH2".
    intro_clause.
    iApply (refines_send with "[IH0] [IH1] [IH2]").
    { by iApply "IH0". }
    { by iApply "IH1". }
    { by iApply "IH2". }
  Qed.

  Lemma bin_log_related_recv Δ Γ e e' :
    ({Δ;Γ} ⊨ e ≤log≤ e' : TAddr) -∗
    ({Δ;Γ} ⊨ Recv e ≤log≤ Recv e' : () + TAddr * TAddr * TNat).
  Proof.
    iIntros "IH".
    intro_clause.
    iApply refines_recv.
    by iApply "IH".
  Qed.

  Context `{!reloc_typingS}.

  Definition valid_addrs_inv  : iProp Σ := ([∗ list] a ∈ valid_addrs, lrel_addr_inv a).

  Theorem fundamental Δ Γ e τ :
    Γ ⊢ₜ e : τ → valid_addrs_inv ⊢ {Δ;Γ} ⊨ e ≤log≤ e : τ
  with fundamental_val  Δ v τ :
    ⊢ᵥ v : τ → valid_addrs_inv ⊢ interp τ Δ v v.
  Proof.
    - iIntros (Ht) "#Inv". destruct Ht.
      + by iApply bin_log_related_var.
      + iIntros (?) "#H /=".
        iApply refines_ret; [done|done|].
        by iApply fundamental_val.
      + iApply bin_log_related_nat_binop; first done; by iApply fundamental.
      + iApply bin_log_related_bool_binop; first done; by iApply fundamental.
      + iApply bin_log_related_nat_unop; first done. by iApply fundamental.
      + iApply bin_log_related_bool_unop; first done. by iApply fundamental.
      + iApply bin_log_related_eq; try done; by iApply fundamental.
      + iApply bin_log_related_pair; by iApply fundamental.
      + iApply bin_log_related_fst; by iApply fundamental.
      + iApply bin_log_related_snd; by iApply fundamental.
      + iApply bin_log_related_injl; by iApply fundamental.
      + iApply bin_log_related_injr; by iApply fundamental.
      + iApply bin_log_related_case; by iApply fundamental.
      + iApply bin_log_related_if; by iApply fundamental.
      + iApply bin_log_related_rec. iModIntro. by iApply fundamental.
      + iApply bin_log_related_app; by iApply fundamental.
      + iApply bin_log_related_tlam. iIntros (A) "!#".  by iApply fundamental.
      + iApply bin_log_related_tapp'; by iApply fundamental.
      + iApply bin_log_related_fold; by iApply fundamental.
      + iApply bin_log_related_unfold; by iApply fundamental.
      + iApply bin_log_related_pack'; by iApply fundamental.
      + iApply bin_log_related_unpack; try by iApply fundamental.
        iIntros (A). by iApply fundamental.
      + iApply bin_log_related_start_node. by iApply fundamental.
      + iApply bin_log_related_send; by iApply fundamental.
      + iApply bin_log_related_recv; by iApply fundamental.
    - iIntros (Hv) "#Inv". destruct Hv; simpl.
      + iSplit; eauto.
      + iExists _; iSplit; eauto.
      + iExists _; iSplit; eauto.
      + iExists _,_,_,_.
        repeat iSplit; eauto; by iApply fundamental_val.
      + iExists _,_. iLeft.
        repeat iSplit; eauto; by iApply fundamental_val.
      + iExists _,_. iRight.
        repeat iSplit; eauto; by iApply fundamental_val.
      + lazymatch goal with |- context [RecV ?fv ?xv ?ev] =>
          rename fv into f; rename xv into x; rename ev into e end.
        lazymatch goal with _ : context [TArrow ?t1 ?t2] |- _ =>
          rename t1 into τ1; rename t2 into τ2 end.
        iLöb as "IH". iIntros (v1 v2) "!# #Hv".
        pose (Γ := (<[f:=(τ1 → τ2)%ty]> (<[x:=τ1]> ∅)):stringmap _).
        pose (γ' := (binder_insert f ((rec: f x := e)%V,(rec: f x := e)%V)
                      (binder_insert x (v1, v2) ∅)):stringmap (val*val)).
        rewrite refines_eq /refines_def.
        iIntros (???) "Hs".
        sp_pures. ewp_pures.
        unshelve iPoseProof (fundamental Δ Γ e τ2 with "Inv []") as "H"; first exact γ'; eauto.
        { rewrite /γ' /Γ. rewrite !binder_insert_fmap fmap_empty.
          iApply (env_ltyped2_insert with "IH").
          iApply (env_ltyped2_insert with "Hv").
          iApply env_ltyped2_empty. }
        rewrite /γ' /=. rewrite !binder_insert_fmap !fmap_empty /=.
        rewrite !subst_map_binder_insert_2_empty.
        rewrite refines_eq /refines_def.
        iApply ("H" with "[% //] [$]").
      + lazymatch goal with _ : ∅ ⊢ₜ ?ev : ?tv |- _ =>
          rename ev into e; rename tv into τ end.
        iIntros (A). iModIntro. iIntros (v1 v2) "_".
        rewrite refines_eq /refines_def.
        iIntros (???) "Hs".
        iPoseProof (fundamental _ ∅ e τ with "Inv []") as "H"; eauto.
        { rewrite fmap_empty. iApply env_ltyped2_empty. }
        rewrite !fmap_empty subst_map_empty.
        rewrite refines_eq /refines_def.
        sp_pures. ewp_pures.
        iApply ("H" with "[% //] [$]").
      + lazymatch goal with _ : (Z.of_nat ?nv ∈ valid_addrs) |- _ => rename nv into n end.
        iExists n. do 2 (iSplit; first done).
        rewrite /valid_addrs_inv.
        destruct (list_elem_of_split valid_addrs n) as (l1 & l2 & ->); first done.
        rewrite big_sepL_app big_sepL_cons.
        iDestruct "Inv" as "(_ & $ & _)".
  Qed.

  Theorem refines_typed τ Δ e :
    ∅ ⊢ₜ e : τ →
    valid_addrs_inv ⊢ REL e << e : interp τ Δ.
  Proof.
    move=> /fundamental Hty.
    iIntros "#Inv".
    iPoseProof (Hty Δ with "Inv []") as "H".
    { rewrite fmap_empty. iApply env_ltyped2_empty. }
    by rewrite !fmap_empty !subst_map_empty.
  Qed.

End fundamental.
