(** Compatibility lemmas for the logical relation *)
(* This file is originally part of ReLoC (typing/fundamental.v), and it has
   been modified for Ficus.

   Copyright: ReLoC developers and contributors
   Copyright (C) 2025-2026 Zichen Zhang, Simon Oddershede Gregersen,
   and Joseph Tassarotti
   SPDX-License-Identifier: BSD-3-Clause OR LGPL-3.0-or-later *)

From Autosubst Require Import Autosubst.
From iris.base_logic.lib Require Import invariants.
From ficus.lib Require Import gmap.
From ficus.rel_logic Require Export model_crashconc compatibility_crashconc.
From ficus.typing.system_f_adisk Require Export interp.
From iris.proofmode Require Export proofmode.

Section fundamental.
  Context `{!disk_typingS, !reloc_adiskGS Σ}.
  Let Ψ := ADISK_PROT. Let Ψ' := SPEC_ADISK_PROT.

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
    {Δ;Γ} ⊨ App e1 e2 ≤log≤ App e1' e2' :  τ2.
  Proof.
    iIntros "IH1 IH2".
    intro_clause.
    iApply (refines_app with "[IH1] [IH2]").
    - by iApply "IH1".
    - by iApply "IH2".
  Qed.

  Lemma bin_log_related_rec Δ (Γ : stringmap type) (f x : binder) (e e' : expr) τ1 τ2 :
    □ ({Δ;<[f:=TArrow τ1 τ2]>(<[x:=τ1]>Γ)} ⊨ e ≤log≤ e' : τ2) -∗
    {Δ;Γ} ⊨ Rec f x e ≤log≤ Rec f x e' : τ1 → τ2.
  Proof.
    iIntros "#Ht".
    intro_clause.
    rewrite refines_eq /refines_def.
    iIntros (???) "Hs".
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
        iApply ("Ht" with "[%] [$]"). done.
      + rewrite !delete_insert_ne; [|done|done].
        rewrite subst_map_insert.
        rewrite !(subst_subst_ne _ x f); [|done|done].
        rewrite !subst_map_insert.
        iApply ("Ht" with "[%] [$]"). done.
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
    iSpecialize ("IH2" with "Hs").
    iApply (ewp_mono with "IH2").
    iIntros (w) "(%w' & Hs & HA)".
    iFrame.
    rewrite (interp_ren_up [] Δ τ2 A). eauto.
  Qed.

  Lemma bin_log_related_fork Δ Γ e e' :
    ({Δ;Γ} ⊨ e ≤log≤ e' : ()) -∗
    {Δ;Γ} ⊨ Fork e ≤log≤ Fork e' : ().
  Proof.
    iIntros "IH".
    intro_clause.
    iApply refines_fork; first set_solver.
    by iApply "IH".
  Qed.

  Lemma bin_log_related_alloc Δ Γ e e' τ :
    ({Δ;Γ} ⊨ e ≤log≤ e' : τ) -∗
    {Δ;Γ} ⊨ ref e ≤log≤ ref e' : TRef τ.
  Proof.
    iIntros "IH".
    intro_clause.
    rewrite /bin_log_related refines_eq /refines_def.
    iIntros (???) "Hs".
    rel_bind_ap e e' "IH" v "(% & Hs & IH)".
    simpl.
    iMod (spec_prot_alloc (spec := spec_thread _ _)  with "[$Hs]")
      as (l') "(Hs & Hl' & _)".
    ewp_alloc l as "Hl".
    iFrame.
    iMod (inv_alloc (nroot .@ "ref" .@ (l,l')) (∃ w1 w2,
             l ↦ w1 ∗ l' ↦ₛ w2 ∗ interp τ Δ w1 w2)%I with "[$Hl $Hl' IH]") as "HN"; eauto.
    by iFrame "HN".
  Qed.

  Lemma refines_load e e' A :
    (REL e << e' @ ⟨W_ADISK⟩ ⊤ <| Ψ ; Ψ' |> : lrel_ref A) -∗
    REL !e << !e' @ ⟨W_ADISK⟩ ⊤ <| Ψ; Ψ' |> : A.
  Proof.
    iIntros "H".
    rewrite refines_eq /refines_def.
    iIntros (???) "Hs".
    sp_bind e'.
    ewp_bind (e).
    iSpecialize ("H" with "[%] Hs"); [apply _|].
    iApply (ewp_wand with "H").
    iIntros (v) "(%v' & Hs & H)".
    iDestruct "H" as (l l' -> ->) "#H".
    simpl.
    iMod (inv_acc with "H") as "(Hinv & Hclose)"; [done|].
    iDestruct "Hinv" as (v1 v2) "(>Hr1 & >Hr2 & #HA)".
    rewrite fill_app /=.
    iMod (spec_prot_load (spec := spec_thread _ _) with "[$Hs $Hr2]") as "(Hs & Hr2)".
    ewp_load.
    iMod ("Hclose" with "[$Hr1 $Hr2 $HA]") as "_".
    by iFrame "∗ #".
  Qed.

  Lemma bin_log_related_load Δ Γ e e' τ :
    ({Δ;Γ} ⊨ e ≤log≤ e' : (TRef τ)) -∗
    {Δ;Γ} ⊨ Load e ≤log≤ Load e' : τ.
  Proof.
    iIntros "IH".
    intro_clause.
    iApply refines_load.
    by iApply "IH".
  Qed.

  Lemma refines_store e1 e2 e1' e2' A :
    (REL e1 << e1' @ ⟨W_ADISK⟩ ⊤ <| Ψ; Ψ' |> : lrel_ref A) -∗
    (REL e2 << e2' @ ⟨W_ADISK⟩ ⊤ <| Ψ;  Ψ' |> : A) -∗
    REL e1 <- e2 << e1' <- e2' @ ⟨W_ADISK⟩ ⊤ <| Ψ; Ψ' |> : lrel_unit.
  Proof.
    iIntros "IH1 IH2".
    rewrite /bin_log_related refines_eq /refines_def.
    iIntros (???) "Hs".
    sp_bind e2'.
    ewp_bind (e2).
    iSpecialize ("IH2" with "[%] Hs"); [apply _|].
    iApply (ewp_wand with "IH2").
    iIntros (v) "(%v' & Hs & HA)".
    rewrite fill_app /=.
    sp_bind e1'.
    ewp_bind e1.
    iSpecialize ("IH1" with "[%] Hs"); [apply _|].
    iApply (ewp_wand with "IH1").
    iIntros (w) "(%w' & Hs & Href)".
    rewrite fill_app /=.
    iDestruct "Href" as (l l') "(% & % & #Hinv)"; simplify_eq/=.
    iMod (inv_acc with "Hinv") as "(H & Hclose)" ; [done|].
    iDestruct "H" as (v1 v2) "(>Hr1 & >Hr2 & _)".
    iMod (spec_prot_store (spec := spec_thread _ _) with "[$Hs $Hr2]") as "(Hs & Hr2)".
    ewp_store.
    iMod ("Hclose" with "[$Hr1 $Hr2 $HA]") as "_".
    by iFrame.
  Qed.

  Lemma bin_log_related_store Δ Γ e1 e2 e1' e2' τ :
    ({Δ;Γ} ⊨ e1 ≤log≤ e1' : TRef τ) -∗
    ({Δ;Γ} ⊨ e2 ≤log≤ e2' : τ) -∗
    {Δ;Γ} ⊨ Store e1 e2 ≤log≤ Store e1' e2' : ().
  Proof.
    iIntros "IH1 IH2".
    intro_clause.
    iApply (refines_store with "[IH1] [IH2]").
    - by iApply "IH1".
    - by iApply "IH2".
  Qed.

  Lemma refines_xchg e1 e1' e2 e2' A :
    (REL e1 << e1' @ ⟨W_ADISK⟩ ⊤ <| Ψ; Ψ' |> : lrel_ref A) -∗
    (REL e2 << e2' @ ⟨W_ADISK⟩ ⊤ <| Ψ; Ψ' |> : A) -∗
    REL Xchg e1 e2 << Xchg e1' e2' @ ⟨W_ADISK⟩ ⊤ <| Ψ; Ψ' |> : A.
  Proof.
    iIntros "H1 H2".
    rewrite refines_eq /refines_def.
    iIntros (???) "Hs".
    sp_bind e2'. ewp_bind (e2).
    iSpecialize ("H2" with "[%] Hs"); [apply _|].
    iApply (ewp_wand with "H2").
    iIntros (v) "(%v' & Hs & #HA)".
    rewrite fill_app /=.
    sp_bind e1'. ewp_bind (e1).
    iSpecialize ("H1" with "[%] Hs"); [apply _|].
    iApply (ewp_wand with "H1").
    iIntros (w) "(%w' & Hs & Href)".
    rewrite fill_app/=.
    iDestruct "Href" as (l l') "(% & % & #Hinv)"; simplify_eq/=.
    iMod (inv_acc with "Hinv") as "(H & Hclose)" ; [done|].
    iDestruct "H" as (v1 v2) "(>Hr1 & >Hr2 & #HA')".
    iMod (spec_prot_xchg (spec := spec_thread _ _) with "[$Hs $Hr2]") as "[Hs Hr2]".
    ewp_xchg.
    iMod ("Hclose" with "[$Hr1 $Hr2 $HA]") as "_".
    by iFrame "∗ #".
  Qed.

  Lemma bin_log_related_xchg Δ Γ e1 e2 e1' e2' τ :
    ({Δ;Γ} ⊨ e1 ≤log≤ e1' : TRef τ) -∗
    ({Δ;Γ} ⊨ e2 ≤log≤ e2' : τ) -∗
    {Δ;Γ} ⊨ Xchg e1 e2 ≤log≤ Xchg e1' e2' : τ.
  Proof.
    iIntros "IH1 IH2".
    intro_clause.
    iApply (refines_xchg with "[IH1] [IH2]").
    - by iApply "IH1".
    - by iApply "IH2".
  Qed.

  Lemma refines_FAA e1 e1' e2 e2' :
    (REL e1 << e1' @ ⟨W_ADISK⟩ ⊤ <| Ψ ; Ψ' |> : lrel_ref lrel_int) -∗
    (REL e2 << e2' @ ⟨W_ADISK⟩ ⊤ <| Ψ ; Ψ' |> : lrel_int) -∗
    REL FAA e1 e2 << FAA e1' e2' @ ⟨W_ADISK⟩ ⊤ <| Ψ; Ψ' |> : lrel_int.
  Proof.
    iIntros "H1 H2".
    rewrite refines_eq /refines_def.
    iIntros (???) "Hs".
    sp_bind e2'. ewp_bind (e2).
    iSpecialize ("H2" with "[%] Hs"); [apply _|].
    iApply (ewp_wand with "H2").
    iIntros (v) "(%v' & Hs & (%z1 & -> & ->))".
    rewrite fill_app /=.
    sp_bind e1'. ewp_bind (e1).
    iSpecialize ("H1" with "[%] Hs"); [apply _|].
    iApply (ewp_wand with "H1").
    iIntros (w) "(%w' & Hs & Href)".
    rewrite fill_app/=.
    iDestruct "Href" as (l l') "(% & % & #Hinv)"; simplify_eq/=.
    iMod (inv_acc with "Hinv") as "(H & Hclose)" ; [done|].
    iDestruct "H" as (v1 v2) "(>Hr1 & >Hr2 & >(%z2 & -> & ->))".
    iMod (spec_prot_faa (spec := spec_thread _ _) with "[$Hs $Hr2]") as "[Hs Hr2]".
    ewp_faa.
    iMod ("Hclose" with "[$Hr1 $Hr2]") as "_"; [eauto|].
    iFrame "∗". eauto.
  Qed.

  Lemma bin_log_related_FAA Δ Γ e1 e2 e1' e2' :
    ({Δ;Γ} ⊨ e1 ≤log≤ e1' : TRef TNat) -∗
    ({Δ;Γ} ⊨ e2 ≤log≤ e2' : TNat) -∗
    {Δ;Γ} ⊨ FAA e1 e2 ≤log≤ FAA e1' e2' : TNat.
  Proof.
    iIntros "IH1 IH2".
    intro_clause.
    iApply (refines_FAA with "[IH1] [IH2]").
    - by iApply "IH1".
    - by iApply "IH2".
  Qed.

  Lemma bin_log_related_CmpXchg Δ Γ e1 e2 e3 e1' e2' e3' τ
    (HEqτ : EqType τ) :
    ({Δ;Γ} ⊨ e1 ≤log≤ e1' : TRef τ) -∗
    ({Δ;Γ} ⊨ e2 ≤log≤ e2' : τ) -∗
    ({Δ;Γ} ⊨ e3 ≤log≤ e3' : τ) -∗
    {Δ;Γ} ⊨ CmpXchg e1 e2 e3 ≤log≤ CmpXchg e1' e2' e3' : TProd τ TBool.
  Proof.
    iIntros "IH1 IH2 IH3".
    intro_clause.
    rewrite /bin_log_related refines_eq /refines_def.
    iIntros (???) "Hs".
    rel_bind_ap e3 e3' "IH3" v3 "(%v3' & Hs & IH3)".
    rel_bind_ap e2 e2' "IH2" v2 "(%v2' & Hs & IH2)".
    rel_bind_ap e1 e1' "IH1" v1 "(%v1' & Hs & IH1)".
    iDestruct "IH1" as (l l') "(% & % & Hinv)". simplify_eq/=; rewrite -/interp.
    iDestruct (eq_type_sound with "IH2") as "<-"; first fast_done.
    iDestruct (eq_type_sound with "IH3") as "<-"; first fast_done.
    iInv (nroot.@ "ref" .@ (l,l')) as (v v') "(>Hv & >Hv' & #H)" "Hclose".

    ewp_cmpxchg as ->|Hneq.
    - iDestruct (eq_type_sound with "H") as "<-"; first fast_done.
      iMod (spec_prot_cmpxchg_suc (spec := spec_thread _ _) with "[$Hs $Hv']") as "[Hs Hv']"; [done|].
      iMod ("Hclose" with "[$]") as "_".
      iFrame.
      iExists _, _. do 2 (iSplitL; [done|]). eauto.
    - iDestruct (eq_type_sound with "H") as "<-"; first fast_done.
      iMod (spec_prot_cmpxchg_fail (spec := spec_thread _ _) with "[$Hs $Hv']") as "[Hs Hv']"; [done|].
      iMod ("Hclose" with "[$]") as "_".
      iFrame "Hs".
      iExists _, _, _, _. do 2 (iSplitL; [done|]). iFrame "#". eauto.
  Qed.

  Lemma refines_adisk_load e e' :
    (REL e << e' @ ⟨W_ADISK⟩ ⊤ <| Ψ; Ψ' |> : lrel_daddr) -∗
    REL ADiskLoad e << ADiskLoad e' @ ⟨W_ADISK⟩ ⊤ <| Ψ; Ψ' |> : lrel_int.
  Proof.
    iIntros "IH".
    rewrite refines_eq /refines_def.
    iIntros (K ? ts) "Hs".
    sp_bind e'. ewp_bind e.
    iSpecialize ("IH" with "[%] Hs"); [apply _|].
    iApply (ewp_wand with "IH").
    iIntros (v) "(%v' & Hs & (%l & -> & -> & %Hl))".
    rewrite fill_app /=.
    iMod adisk_world_open as (D B) "(%HD & %HB & HDs & HB & HBs & Hc)".
    assert (is_Some (D !! l)) as [z Hz].
    { apply elem_of_dom. rewrite HD elem_of_disk_dom. lia. }
    iDestruct (big_sepM_sep with "HDs") as "[HDl HDs]".
    assert (dom ((λ z : Z, #(LitInt z)) <$> B) ⊆ dom ((λ z : Z, #(LitInt z)) <$> D)) as HBD.
    { by rewrite !dom_fmap_L HD. }
    assert (((λ z : Z, #(LitInt z)) <$> D) !! l = Some #z) as Hl'.
    { by rewrite lookup_fmap Hz. }
    (* the implementation writes back a part [Bz] of its buffer *)
    ewp_apply (ewp_adisk_buf_load l #z _ _ _ _ HBD Hl' with "[HB HDl]") as (Bf) "(%HBf & HB & HDl)".
    { iNext. iFrame "HB". by rewrite big_sepM_fmap. }
    destruct (fmap_subseteq_inv _ B Bf HBf) as (Bz & HBz & <-).
    (* the specification writes back the same part *)
    iMod (spec_prot_adisk_load_guard (spec_thread _ _)
            (ghost_var reloc_adiskGS_crash_name (1/2) false) l #z _ _
            ((λ z : Z, #(LitInt z)) <$> Bz) _ _ _ HBD Hl' (map_fmap_mono _ _ _ HBz)
            with "[$Hs $HBs HDs $Hc]") as "(Hs & HBs & HDs & Hc)".
    { by rewrite big_sepM_fmap. }
    iMod (adisk_world_close with "[HDl HDs HB HBs Hc]") as "_".
    { iExists (Bz ∪ D), (B ∖ Bz). iFrame "Hc".
      rewrite !map_fmap_difference. iFrame "HB HBs".
      iSplit.
      { iPureIntro. apply subseteq_dom in HBz. rewrite dom_union_L HD. set_solver. }
      iSplit.
      { iPureIntro. rewrite dom_difference_L. set_solver. }
      iApply big_sepM_sep.
      rewrite -!map_fmap_union !big_sepM_fmap. iFrame. }
    iModIntro. iFrame "Hs".
    rewrite lookup_fmap. destruct (B !! l) as [z'|]; by iExists _.
  Qed.

  Lemma bin_log_related_adisk_load Δ Γ e e' :
    ({Δ;Γ} ⊨ e ≤log≤ e' : TDAddr) -∗
    {Δ;Γ} ⊨ ADiskLoad e ≤log≤ ADiskLoad e' : TNat.
  Proof.
    iIntros "IH".
    intro_clause.
    iApply refines_adisk_load.
    by iApply "IH".
  Qed.

  Lemma refines_adisk_store e1 e2 e1' e2' :
    (REL e1 << e1' @ ⟨W_ADISK⟩ ⊤ <| Ψ; Ψ' |> : lrel_daddr) -∗
    (REL e2 << e2' @ ⟨W_ADISK⟩ ⊤ <| Ψ; Ψ' |> : lrel_int) -∗
    REL ADiskStore e1 e2 << ADiskStore e1' e2' @ ⟨W_ADISK⟩ ⊤ <| Ψ; Ψ' |> : lrel_unit.
  Proof.
    iIntros "IH1 IH2".
    rewrite refines_eq /refines_def.
    iIntros (K ? ts) "Hs".
    sp_bind e2'. ewp_bind e2.
    iSpecialize ("IH2" with "[%] Hs"); [apply _|].
    iApply (ewp_wand with "IH2").
    iIntros (v) "(%v' & Hs & (%n & -> & ->))".
    rewrite fill_app /=.
    sp_bind e1'. ewp_bind e1.
    iSpecialize ("IH1" with "[%] Hs"); [apply _|].
    iApply (ewp_wand with "IH1").
    iIntros (w) "(%w' & Hs & (%l & -> & -> & %Hl))".
    rewrite fill_app /=.
    iMod adisk_world_open as (D B) "(%HD & %HB & HDs & HB & HBs & Hc)".
    assert (l ∈ disk_dom) as Hldom by (apply elem_of_disk_dom; lia).
    iDestruct (big_sepM_sep with "HDs") as "[HDl HDs]".
    assert (<[l:=#n]> ((λ z : Z, #(LitInt z)) <$> B) =
            (λ z : Z, #(LitInt z)) <$> <[l:=n]> B) as Hins.
    { by rewrite fmap_insert. }
    assert (dom (<[l:=#n]> ((λ z : Z, #(LitInt z)) <$> B)) ⊆
            dom ((λ z : Z, #(LitInt z)) <$> D)) as HBD.
    { rewrite dom_insert_L !dom_fmap_L HD. set_solver. }
    (* the implementation writes back a part [Bz] of its buffer *)
    ewp_apply (ewp_adisk_buf_store l #n _ _ _ _ HBD with "[HB HDl]") as (Bf) "(%HBf & HB & HDl)".
    { iNext. iFrame "HB". by rewrite big_sepM_fmap. }
    rewrite Hins in HBf. destruct (fmap_subseteq_inv _ _ Bf HBf) as (Bz & HBz & <-).
    assert ((λ z : Z, #(LitInt z)) <$> Bz ⊆ <[l:=#n]> ((λ z : Z, #(LitInt z)) <$> B))
      as HBfz.
    { rewrite Hins. by apply map_fmap_mono. }
    (* the specification writes back the same part *)
    iMod (spec_prot_adisk_store_guard (spec_thread _ _)
            (ghost_var reloc_adiskGS_crash_name (1/2) false) l #n _ _
            ((λ z : Z, #(LitInt z)) <$> Bz) _ _ _ HBD HBfz
            with "[$Hs $HBs HDs $Hc]") as "(Hs & HBs & HDs & Hc)".
    { by rewrite big_sepM_fmap. }
    iMod (adisk_world_close with "[HDl HDs HB HBs Hc]") as "_".
    { iExists (Bz ∪ D), (<[l:=n]> B ∖ Bz). iFrame "Hc".
      rewrite Hins !map_fmap_difference. iFrame "HB HBs".
      iSplit.
      { iPureIntro. apply subseteq_dom in HBz. rewrite dom_insert_L in HBz.
        rewrite dom_union_L HD. set_solver. }
      iSplit.
      { iPureIntro. rewrite dom_difference_L dom_insert_L. set_solver. }
      iApply big_sepM_sep.
      rewrite -!map_fmap_union !big_sepM_fmap. iFrame. }
    iModIntro. iFrame "Hs". done.
  Qed.

  Lemma bin_log_related_adisk_store Δ Γ e1 e2 e1' e2' :
    ({Δ;Γ} ⊨ e1 ≤log≤ e1' : TDAddr) -∗
    ({Δ;Γ} ⊨ e2 ≤log≤ e2' : TNat) -∗
    {Δ;Γ} ⊨ ADiskStore e1 e2 ≤log≤ ADiskStore e1' e2' : ().
  Proof.
    iIntros "IH1 IH2".
    intro_clause.
    iApply (refines_adisk_store with "[IH1] [IH2]").
    - by iApply "IH1".
    - by iApply "IH2".
  Qed.

  Lemma refines_adisk_barrier :
    ⊢ REL ADiskBarrier << ADiskBarrier @ ⟨W_ADISK⟩ ⊤ <| Ψ; Ψ' |> : lrel_unit.
  Proof.
    rewrite refines_eq /refines_def.
    iIntros (K ? ts) "Hs".
    iMod adisk_world_open as (D B) "(%HD & %HB & HDs & HB & HBs & Hc)".
    iDestruct (big_sepM_sep with "HDs") as "[HDl HDs]".
    iEval (rewrite -(big_sepM_fmap (λ z : Z, #(LitInt z)) (λ l d, l d↦ d)%I)) in "HDl".
    iEval (rewrite -(big_sepM_fmap (λ z : Z, #(LitInt z)) (λ l d, l d↦ₛ d)%I)) in "HDs".
    assert (dom ((λ z : Z, #(LitInt z)) <$> B) ⊆ dom ((λ z : Z, #(LitInt z)) <$> D)) as HBD.
    { by rewrite !dom_fmap_L HD. }
    iMod (spec_prot_adisk_barrier_guard (spec_thread _ _)
            (ghost_var reloc_adiskGS_crash_name (1/2) false) with "[$Hs $HBs $HDs $Hc]")
      as "(Hs & HBs & HDs & Hc)"; first done.
    ewp_apply (ewp_adisk_buf_barrier with "[$HB $HDl]") as "[HB HDl]"; first done.
    iMod (adisk_world_close with "[HB HBs HDl HDs Hc]") as "_".
    { iExists (B ∪ D), ∅. rewrite !fmap_empty. iFrame "HB HBs Hc".
      iSplit. { iPureIntro. rewrite dom_union_L. set_solver. }
      iSplit. { iPureIntro. rewrite dom_empty_L. set_solver. }
      rewrite -!map_fmap_union !big_sepM_fmap. iApply big_sepM_sep. iFrame. }
    iModIntro. iFrame "Hs". done.
  Qed.

  Lemma bin_log_related_adisk_barrier Δ Γ :
    ⊢ {Δ;Γ} ⊨ ADiskBarrier ≤log≤ ADiskBarrier : ().
  Proof.
    intro_clause.
    iApply refines_adisk_barrier.
  Qed.

  Theorem fundamental Δ Γ e τ :
    Γ ⊢ₜ e : τ → ⊢ {Δ;Γ} ⊨ e ≤log≤ e : τ
  with fundamental_val Δ v τ :
    ⊢ᵥ v : τ → ⊢ interp τ Δ v v.
  Proof.
    - intros Ht. destruct Ht.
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
      + iApply bin_log_related_rec. by iApply fundamental.
      + iApply bin_log_related_app; by iApply fundamental.
      + iApply bin_log_related_tlam. iIntros (A) "!#".  by iApply fundamental.
      + iApply bin_log_related_tapp'; by iApply fundamental.
      + iApply bin_log_related_fold; by iApply fundamental.
      + iApply bin_log_related_unfold; by iApply fundamental.
      + iApply bin_log_related_pack'; by iApply fundamental.
      + iApply bin_log_related_unpack; try by iApply fundamental.
        iIntros (A). by iApply fundamental.
      + iApply bin_log_related_fork. by iApply fundamental.
      + iApply bin_log_related_alloc. by iApply fundamental.
      + iApply bin_log_related_load. by iApply fundamental.
      + iApply bin_log_related_store; by iApply fundamental.
      + iApply bin_log_related_xchg; by iApply fundamental.
      + iApply bin_log_related_FAA; by iApply fundamental.
      + iApply bin_log_related_CmpXchg; eauto; by iApply fundamental.
      + iApply bin_log_related_adisk_load; by iApply fundamental.
      + iApply bin_log_related_adisk_store; by iApply fundamental.
      + iApply bin_log_related_adisk_barrier.
    - intros Hv. destruct Hv; simpl.
      + iSplit; eauto.
      + iExists _; iSplit; eauto.
      + iExists _. iPureIntro. split_and!; [done|done|lia|lia].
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
        iPoseProof (fundamental Δ Γ e τ2 $! γ' with "[] ") as "H"; eauto.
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
        iPoseProof (fundamental _ ∅ e τ $! ∅ with "[]") as "H"; eauto.
        { rewrite fmap_empty. iApply env_ltyped2_empty. }
        rewrite !fmap_empty subst_map_empty.
        rewrite refines_eq /refines_def.
        sp_pures. ewp_pures.
        iApply ("H" with "[% //] [$]").
  Qed.

  Theorem refines_typed τ Δ e :
    ∅ ⊢ₜ e : τ →
    ⊢ REL e << e @ ⟨W_ADISK⟩ ⊤ <| Ψ; Ψ' |> : interp τ Δ.
  Proof.
    move=> /fundamental Hty.
    iPoseProof (Hty Δ with "[]") as "H".
    { rewrite fmap_empty. iApply env_ltyped2_empty. }
    by rewrite !fmap_empty !subst_map_empty.
  Qed.

End fundamental.
