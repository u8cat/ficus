(* This file is part of Ficus.

   Copyright (C) 2025-2026 Zichen Zhang, Simon Oddershede Gregersen,
   and Joseph Tassarotti
   SPDX-License-Identifier: BSD-3-Clause OR LGPL-3.0-or-later *)

From iris.proofmode Require Import proofmode.
From iris.bi Require Import fixpoint_mono.
From ficus.lib Require Import bounded_map.
From ficus.language Require Export peff_lang iris_language.
From ficus.program_logic Require Export wupd protocols.

Class spec_gen `{!wupdGS Σ} (spec : expr → iProp Σ) := {
  spec_prim_step e κ e' W :
    (* Note that we do not use [pure_prim_step] as it also enforces determinacy *)
    prim_step e κ e' → spec e ⊢ |=⟨W⟩=> spec e'
}.

Class spec_prot_gen `{!wupdGS Σ} spec W Ψ := {
  step_prot v Φ k :
    iEff_car Ψ v Φ -∗ spec (Eff v k)-∗
    |=⟨W⟩=> ∃ (w : val), spec (fill k w) ∗ Φ w;
}.

Lemma spec_prot_gen_smono `{!wupdGS Σ} spec W W' Ψ Ψ' `{!spec_prot_gen spec W Ψ} :
  W ⊑ W' → (⊢ (Ψ' ⊑ Ψ)%ieff) → spec_prot_gen spec W' Ψ'.
Proof.
  intros HmonoW HmonoΨ.
  constructor => v Φ k.
  iIntros "HΨ' Hs".
  iDestruct (HmonoΨ with "HΨ'") as "HΨ".
  iApply (wupd_world_mono W W' _ HmonoW).
  iApply (step_prot with "HΨ Hs").
Qed.

Corollary spec_prot_gen_mono `{!wupdGS Σ} spec W Ψ Ψ' `{!spec_prot_gen spec W Ψ} :
  (⊢ (Ψ' ⊑ Ψ)%ieff) → spec_prot_gen spec W Ψ'.
Proof. intros H. by apply (spec_prot_gen_smono spec W W Ψ Ψ'). Qed.

Corollary spec_prot_gen_world_mono `{!wupdGS Σ} spec W W' Ψ `{!spec_prot_gen spec W Ψ} :
  W ⊑ W' → spec_prot_gen spec W' Ψ.
Proof. intros H. apply (spec_prot_gen_smono spec W W' Ψ Ψ); [done|apply iEff_le_refl]. Qed.

Section spec_theory.
  Context `{!wupdGS Σ, !spec_gen spec}.

  Lemma step_pure_prim_step K e e' W :
    pure_prim_step e e' →
    spec (fill K e) ⊢ |=⟨W⟩=> spec (fill K e').
  Proof.
    iIntros (?).
    iApply spec_prim_step.
    by apply pure_prim_step_fill.
  Qed.

  Lemma step_pure K e e' W :
    rtc pure_prim_step e e' →
    spec (fill K e) ⊢ |=⟨W⟩=> spec (fill K e').
  Proof.
    intros Hsteps.
    iInduction Hsteps as [|] "IH".
    { by iIntros "$". }
    iIntros "H".
    iMod (step_pure_prim_step with "H") as "H"; [done|].
    by iApply "IH".
  Qed.

  (** Effects *)
  Lemma step_cont K k (w : val) W :
    spec (fill K (ContV k w)) ⊢ |=⟨W⟩=> spec (fill K (fill k w)).
  Proof.
    iIntros "Hs".
    iApply (step_pure_prim_step with "Hs").
    apply pure_prim_step_Cont.
  Qed.

  Lemma step_trywith K v k e e' W :
    spec (fill K (TryWith (Eff v k) e e')) ⊢ |=⟨W⟩=> spec (fill K (e v (ContV k))).
  Proof.
    iIntros "Hs".
    iApply (step_pure_prim_step with "Hs").
    constructor.
    - eapply (Ectx_prim_step _ _ _ []); [done|done|]. constructor.
    - intros ?? (?&?)%prim_step_inv_TryWithEff. by simplify_eq.
  Qed.

  Lemma step_pick (b : bool) W K :
    spec (fill K Pick) ⊢ |=⟨W⟩=> spec (fill K #b).
  Proof.
    iApply spec_prim_step.
    eapply Ectx_prim_step; [done|done|].
    constructor.
  Qed.

  Lemma step_observe (v : val) W K :
    spec (fill K (Observe (Val v))) ⊢ |=⟨W⟩=> spec (fill K #()).
  Proof.
    iApply spec_prim_step.
    eapply Ectx_prim_step; [done|done|].
    constructor.
  Qed.

  Lemma step_prot' `{!spec_prot_gen spec W Ψ} v Φ k k' `{NeutralEctx k} :
    iEff_car Ψ v Φ -∗
    spec (fill k (Eff v k'))-∗
    |=⟨W⟩=> ∃ (w : val), spec (fill (k ++ k') w) ∗ Φ w.
  Proof.
    iIntros "HΨ Ht".
    iMod (step_pure [] with "Ht") as "Ht".
    { apply rtc_pure_prim_step_Eff. }
    by iApply (step_prot with "HΨ Ht").
  Qed.
End spec_theory.

Definition spec_handler_ctx_pre `{!wupdGS Σ} `{!spec_gen spec} (W : iWorld Σ) (Ψ : iEff Σ)
  : (ectx -d> iPropO Σ) → (ectx -d> iPropO Σ) :=
  (λ spec_handler_ctx h,
    (∀ (v : val),
        spec (fill h v) =⟨W⟩=∗ spec v) ∧

    (∀ (v : val) (k : ectx) Φ,
        spec (fill h (Eff v k)) ∗ iEff_car Ψ v Φ =⟨W⟩=∗
        ∃ (w : val) (h' : ectx), spec (fill h' (fill k w)) ∗ spec_handler_ctx h' ∗ Φ w)
  )%I.

Local Instance spec_handler_ctx_pre_mono `{!wupdGS Σ} `{!spec_gen spec} W Ψ :
  BiMonoPred (spec_handler_ctx_pre W Ψ).
Proof.
  constructor.
  - iIntros (????) "#HΦΨ". iIntros (?) "H".
    rewrite /spec_handler_ctx_pre.
    repeat iSplit.
    + iIntros (?) "Hs". iDestruct "H" as "[H _]".
      by iMod ("H" with "Hs") as "$".
    + iIntros (???) "(Hs & Heff)". iDestruct "H" as "(_ & H)".
      iMod ("H" with "[$Hs $Heff //]") as (??) "($&?&$)".
      iModIntro. by iApply "HΦΨ".
  - intros ??? ?? ->%leibniz_equiv. solve_proper.
Qed.

Definition spec_handler_ctx_def `{!wupdGS Σ} `{!spec_gen spec} W Ψ :=
    bi_greatest_fixpoint (spec_handler_ctx_pre W Ψ).
Definition spec_handler_ctx_aux `{!wupdGS Σ} `{!spec_gen spec} : seal spec_handler_ctx_def.
Proof. by eexists. Qed.
Definition spec_handler_ctx `{!wupdGS Σ} `{!spec_gen spec} := spec_handler_ctx_aux.(unseal).
Definition spec_handler_ctx_eq `{!wupdGS Σ} `{!spec_gen spec} : spec_handler_ctx = spec_handler_ctx_def
  := spec_handler_ctx_aux.(seal_eq).

Section spec_handler_ctx.
  Context `{!wupdGS Σ} `{!spec_gen spec}.

  Global Lemma spec_handler_ctx_unfold W Ψ h :
    spec_handler_ctx W Ψ h ⊣⊢ spec_handler_ctx_pre W Ψ (spec_handler_ctx W Ψ) h.
  Proof.
    rewrite spec_handler_ctx_eq /spec_handler_ctx_def greatest_fixpoint_unfold //.
  Qed.

  Global Instance spec_handler_ctx_ne n :
    Proper (dist n ==> dist n ==> (=) ==> dist n) spec_handler_ctx.
  Proof.
    intros ??? ??? ???. simplify_eq.
    rewrite spec_handler_ctx_eq /spec_handler_ctx_def.
    apply greatest_fixpoint_ne; [|done].
    intros ??. rewrite /spec_handler_ctx_pre.
    do 5 f_equiv.
    { done. }
    { done. }
    do 4 f_equiv.
    { by apply iEff_car_ne. }
    { done. }
    { done. }
  Qed.

  Global Instance spec_handler_ctx_proper :
    Proper ((≡) ==> (≡) ==> (≡) ==> (≡)) spec_handler_ctx.
  Proof.
    intros ??? ??? ??->%leibniz_equiv. apply equiv_dist=>n.
    apply spec_handler_ctx_ne => //; by apply equiv_dist.
  Qed.

  Lemma spec_handler_ctx_nil W :
    ⊢ spec_handler_ctx W ⊥ [].
  Proof.
    rewrite spec_handler_ctx_eq /spec_handler_ctx_def.
    iApply (greatest_fixpoint_coiter (spec_handler_ctx_pre W ⊥) (λ h, ⌜h=[]⌝%I) with "[] [//]").
    iIntros "!> % ->". repeat iSplit.
    - iIntros (?).  auto.
    - iIntros (???) "[? ?] //".
  Qed.

  Lemma spec_handler_ctx_mono Ψ Ψ' W W' h :
    (W' ⊑ W)%iworld →
    □ (∀ v Φ, iEff_car Ψ v Φ -∗ iEff_car Ψ' v Φ) -∗
    spec_handler_ctx W' Ψ' h -∗ spec_handler_ctx W Ψ h.
  Proof.
    iIntros (HWmon) "#HΨmono Hh".
    iEval (rewrite spec_handler_ctx_eq /spec_handler_ctx_def).
    iApply (greatest_fixpoint_coiter _ (λ h, spec_handler_ctx W' Ψ' h)%I with "[] [$Hh]").
    iIntros "!>" (?) "Hh". rewrite spec_handler_ctx_unfold. iSplit.
    - iIntros (?) "Hs".
      iApply (wupd_world_mono); [done|].
      iDestruct "Hh" as "[H _]". by iMod ("H" with "Hs").
    - iDestruct "Hh" as "[_ H]".
      iIntros (???) "[Hs HΨ]".
      iDestruct ("HΨmono" with "HΨ") as "HΨ'".
      iApply (wupd_world_mono); [done|].
      by iMod ("H" with "[$Hs $HΨ']") as (??) "($ & $ & $)".
  Qed.

  Lemma spec_handler_ctx_elim_world h W Ψ :
    spec_handler_ctx W Ψ h =⟨W, ⊥⟩=∗ spec_handler_ctx ⊥ Ψ h .
  Proof.
    iIntros "Hh".
    iEval (rewrite spec_handler_ctx_eq /spec_handler_ctx_def).
    iApply wupd_world_intro; [world_solver|]. iIntros "HW".
    iApply (greatest_fixpoint_coiter _ (λ h, spec_handler_ctx W Ψ h ∗ (|=⟨⊥,W⟩=> emp))%I with "[] [$Hh $HW]"). clear.
    iIntros "!>" (?) "[Hh HW]". rewrite spec_handler_ctx_unfold. iSplit.
    - iIntros (?) "Hs".
      iDestruct "Hh" as "[H _]".
      iSpecialize ("H" with "Hs").
      iMod "HW" as "_". iMod "H" as "$".
      iApply wupd_world_intro_discard; [world_solver|done].
    - iDestruct "Hh" as "[_ H]".
      iIntros (???) "[Hs HΨ]".
      iSpecialize ("H" with "[$Hs $HΨ]").
      iMod "HW" as "_". iMod "H" as (??) "($ & $ & $)".
      iApply wupd_world_intro; [world_solver|]. auto.
  Qed.

End spec_handler_ctx.

Section spec_prot.
  Context `{!wupdGS Σ} `{!spec_gen spec}.

  Definition spec_prot e W Ψ : iProp Σ :=
    ∃ h, spec (fill h e) ∗ spec_handler_ctx W Ψ h.

  #[global] Instance spec_prot_proper :
    Proper ((=) ==> (≡) ==> (≡) ==> (≡)) spec_prot.
  Proof. solve_proper. Qed.

  #[global] Instance spec_prot_ne n :
    Proper ((=) ==> (dist n) ==> (dist n) ==> (dist n)) spec_prot.
  Proof. solve_proper. Qed.

  Lemma spec_prot_world_mono W' W Ψ e:
   (W ⊑ W')%iworld → spec_prot e W Ψ ⊢ spec_prot e W' Ψ.
  Proof.
    iIntros (HW) "(% & $ & H)".
    iApply (spec_handler_ctx_mono _ Ψ with "[] H"); auto.
  Qed.

  Lemma spec_prot_prot_mono Ψ Ψ' e W :
    (Ψ ⊑ Ψ')%ieff -∗
   spec_prot e W Ψ' -∗ spec_prot e W Ψ.
  Proof. iIntros "H (% & $ & ?)". by iApply (spec_handler_ctx_mono with "H"). Qed.

  Lemma spec_prot_elim_world e W Ψ :
    spec_prot e W Ψ =⟨W, ⊥⟩=∗ spec_prot e ⊥ Ψ.
  Proof. iIntros "(% & $ & ?)". by iApply spec_handler_ctx_elim_world. Qed.

  Global Instance spec_prot_spec_gen W Ψ : spec_gen (λ e, spec_prot e W Ψ).
  Proof.
    constructor => e κ e' W'.
    iIntros (Hstep) "(% & Hs & $)".
    iApply spec_prim_step; last done.
    eapply Ectx_prim_step'; eauto.
  Qed.

  Global Instance spec_prot_spec_prot_gen W Ψ : spec_prot_gen (λ e, spec_prot e W Ψ) W Ψ.
  Proof.
    constructor => v Φ k.
    iIntros "HΨ (% & Hs & Hh)".
    rewrite spec_handler_ctx_unfold /spec_handler_ctx_pre.
    iDestruct "Hh" as "(_ & Hh)".
    by iMod ("Hh" $! _ _ Φ with "[$HΨ $Hs //]") as (??) "($ & $ & $)".
  Qed.
End spec_prot.

(** ** tactics *)
From iris.proofmode Require Import base coq_tactics ltac_tactics reduction proofmode classes.
From ficus.program_logic Require Import tactics.

Lemma tac_spec_bind_gen `{!wupdGS Σ, !spec_gen spec} Δ Δ' i p e e' Q :
  envs_lookup i Δ = Some (p, spec e)%I →
  e = e' →
  envs_simple_replace i p (Esnoc Enil i (spec e')) Δ = Some Δ' →
  (envs_entails Δ' Q) →
  (envs_entails Δ Q).
Proof.
  rewrite envs_entails_unseal. intros; subst. simpl.
  rewrite envs_simple_replace_sound // /=.
  destruct p; rewrite /= ?right_id; by rewrite bi.wand_elim_r.
Qed.

Lemma tac_spec_bind `{!wupdGS Σ, !spec_gen spec} e' Δ Δ' i p K' e Q :
  envs_lookup i Δ = Some (p, spec e)%I →
  e = fill K' e' →
  envs_simple_replace i p (Esnoc Enil i (spec (fill K' e'))) Δ = Some Δ' →
  (envs_entails Δ' Q) →
  (envs_entails Δ Q).
Proof. intros. by eapply tac_spec_bind_gen. Qed.

Ltac reshape_expr_greatest' e tac :=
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
    | TryWith ?e1 ?e2 ?e3   => add_item (TryWithCtx e2 e3) k e1
    | Observe ?e            => add_item ObserveCtx k e
  end
  with add_item f k e := go (f :: k) e
  in go ([] : ectx) e.

Ltac spec_bind_helper :=
  simpl;
  lazymatch goal with
  | |- fill ?K ?e = fill _ ?efoc =>
     reshape_expr_greatest' e ltac:(fun K' e' =>
       unify e' efoc;
       let K'' := eval cbn[app] in (K++K') in
         replace (fill K e) with (fill K'' e') by (by rewrite ?fill_app))
  | |- ?e = fill _ ?efoc =>
     reshape_expr_greatest' e ltac:(fun K' e' =>
       unify e' efoc;
       replace e with (fill K' e') by (by rewrite ?fill_app))
  end; reflexivity.

Tactic Notation "spec_normalise" "sp:" open_constr(spec) :=
  iStartProof;
  eapply (tac_spec_bind_gen (spec:=spec));
    [iAssumptionCore (* prove the lookup *)
    | lazymatch goal with
      | |- fill ?K ?e = _ =>
          by rewrite /= ?fill_app /= -?fill_app
      | |- ?e = _ => try fast_done
      end
    |reflexivity
    |(* new goal *)].

Tactic Notation "spec_normalise" := spec_normalise sp:_.

Tactic Notation "spec_bind" open_constr(efoc) "sp:" open_constr(spec) :=
  iStartProof;
  eapply (tac_spec_bind (spec:=spec) efoc);
    [iAssumptionCore (* prove the lookup *)
    |spec_bind_helper (* do actual work *)
    |reflexivity
    |(* new goal *)].

Tactic Notation "spec_bind" open_constr(efoc) := spec_bind efoc sp:_.

Lemma tac_spec_pure `{!wupdGS Σ, !spec_gen spec} e K e1 e2 Δ1 i1 e' ψ Q W :
  e = fill K e1 →
  pure_prim_step e1 e2 →
  (∀ P, ElimModal ψ false false (|=⟨W⟩=> P) P Q Q) →
  envs_lookup i1 Δ1 = Some (false, spec e)%I →
  ψ →
  e' = fill K e2 →
  match envs_simple_replace i1 false (Esnoc Enil i1 (spec e')) Δ1 with
  | Some Δ2 => envs_entails Δ2 Q
  | None => False
  end →
  envs_entails Δ1 Q.
Proof.
  rewrite envs_entails_unseal. intros -> Hpure ? HΔ1 Hψ -> ?.
  destruct (envs_simple_replace _ _ _ _) as [Δ2|] eqn:HΔ2; try done.
  rewrite (envs_simple_replace_sound Δ1 Δ2 i1) //; simpl.
  rewrite right_id.
  rewrite step_pure_prim_step //.
  rewrite -[Q]elim_modal // /=.
  apply bi.sep_mono_r.
  apply bi.wand_intro_l.
  by rewrite bi.wand_elim_r.
Qed.

Ltac solve_pure_prim_step :=
  lazymatch goal with
  | |- pure_prim_step ?e _ =>
      lazymatch e with
      | UnOp _ (Val _) => apply pure_prim_step_UnOp; try done
      | BinOp _ (Val _) (Val _) => apply pure_prim_step_BinOp; try done
      | App (Val (RecV _ _ _)) (Val _) => apply pure_prim_step_beta
      | Rec _ _ _ => apply pure_prim_step_Rec
      | InjL (Val _) => apply pure_prim_step_InjL
      | InjR (Val _) => apply pure_prim_step_InjR
      | Case (Val (InjLV _)) _ _ => apply pure_prim_step_Case_InjL
      | Case (Val (InjRV _)) _ _ => apply pure_prim_step_Case_InjR
      | If (Val (LitV (LitBool _))) _ _ => apply pure_prim_step_If
      | Pair (Val _ ) (Val _) => apply pure_prim_step_Pair
      | Fst (Val (PairV _ _)) => apply pure_prim_step_Fst
      | Snd (Val (PairV _ _)) => apply pure_prim_step_Snd
      | TryWith (Val _) _ _ => apply pure_prim_step_TryWithVal
      | TryWith (Eff _ _) _ _ => apply pure_prim_step_TryWithEff
      | App (Val (ContV _)) (Val _) => apply pure_prim_step_Cont
      | Do (Val _) => apply pure_prim_step_Do
      | _ => fail "solve_pure_prim_step: no matching case"
      end
  | _ => fail "solve_pure_prim_step: goal not a 'pure_prim_step'"
  end.

Tactic Notation "spec_pure" open_constr(ef) "sp:" open_constr(spec) :=
  iStartProof;
  eapply (tac_spec_pure (spec:=spec));
    [|
    |tc_solve || fail "spec_pure: cannot eliminate modality in the goal"
    |iAssumptionCore || fail "spec_pure: cannot find 'spec'"
    | | |];
  [lazymatch goal with
      | |- fill ?K ?e = fill ?K' ?e' =>
          reshape_expr_greatest e ltac:(fun K'' e'' =>
            unify e' ef;
            eassert (pure_prim_step e'' _) by solve_pure_prim_step;
            unify e'' e'; unify K' (K ++ K''));
          rewrite ?fill_app //
      | |- ?e = fill ?K' ?e' =>
          reshape_expr_greatest e ltac:(fun K'' e'' =>
          unify e' ef;
          eassert (pure_prim_step e'' _) by solve_pure_prim_step;
          unify e'' e'; unify K'' K'; done)
     end
    |solve_pure_prim_step
    |try (exact I || reflexivity)
    |simpl; reflexivity
    |pm_reduce; spec_normalise sp:spec].

Tactic Notation "spec_pure" open_constr(ef) := spec_pure ef sp:_.
Tactic Notation "spec_pure" "sp:" open_constr(spec) := spec_pure _ sp:spec.
Tactic Notation "spec_pure" := spec_pure _ sp:_.

Tactic Notation "spec_pures" "sp:" open_constr(spec) := repeat spec_pure sp:spec.
Tactic Notation "spec_pures" := repeat spec_pure.

(** Tests  *)
Goal forall `{!wupdGS Σ, !spec_gen spec} W,
  spec (#1 + #1 + #1)%E ⊢ |=⟨W⟩=> spec #3.
Proof.
  iIntros (?????) "Hs".
  spec_pure (#1 + #1)%E.
  spec_pure _.
  done.
Qed.

Goal forall `{!wupdGS Σ, !spec_gen spec} W K,
  spec (fill K (#1 + #1 + #1))%E ⊢ |=⟨W⟩=> spec (fill K #3).
Proof.
  iIntros (??????) "Hs".
  spec_pures.
  done.
Qed.

Tactic Notation "sp_normalise" :=
  iStartProof;
  lazymatch goal with
  | |- context[environments.Esnoc _ ?H (@spec_prot _ _ ?spec _ _ ?W ?Ψ)] =>
      spec_normalise sp:(λ e,spec_prot (spec:=spec) e W Ψ)
  end.

Tactic Notation "sp_bind" open_constr(efoc) :=
  iStartProof;
  lazymatch goal with
  | |- context[environments.Esnoc _ ?H (@spec_prot _ _ ?spec _ _ ?W ?Ψ)] =>
      spec_bind efoc sp:(λ e, spec_prot (spec:=spec) e W Ψ)
  end.

Tactic Notation "sp_pure" open_constr(ef) :=
  iStartProof;
  lazymatch goal with
  | |- context[environments.Esnoc _ ?H (@spec_prot _ _ ?spec _ _ ?W ?Ψ)] =>
    spec_pure ef sp:(λ e, spec_prot (spec:=spec) e W Ψ)
  end.

Tactic Notation "sp_pure" := sp_pure _.
Tactic Notation "sp_pures" := repeat sp_pure.

(** Tests  *)
Goal forall `{!wupdGS Σ, !spec_gen spec} W W' Ψ `{!inW W W'},
  spec_prot (#1 + #1 + #1)%E W' Ψ ⊢ |=⟨W⟩=> spec_prot #3 W' Ψ.
Proof.
  iIntros (????????) "Hs".
  sp_pure (#1 + #1)%E.
  sp_pure _.
  done.
Qed.

Goal forall `{!wupdGS Σ, !spec_gen spec} W K Ψ,
  spec_prot (fill K (#1 + #1 + #1))%E W Ψ ⊢ |=⟨W⟩=> spec_prot (fill K #3) W Ψ.
Proof.
  iIntros (???????) "Hs".
  sp_pures.
  done.
Qed.

Goal forall `{!wupdGS Σ, !spec_gen spec} W Ψ,
  spec_prot (#1 + #1 + #1)%E W Ψ ⊢ |=⟨W⟩=> spec_prot #3 W Ψ.
Proof.
  iIntros (??????) "Hs".
  sp_bind (#1 + #1)%E.
  sp_pure.
  sp_pure _.
  done.
Qed.
