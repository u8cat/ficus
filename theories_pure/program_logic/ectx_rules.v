(* ectx_rules.v *)
(* This file is adapted from Hazel (program_logic/basic_reasoning_rules.v).

   Copyright (C) 2020-2024 Paulo Emílio de Vilhena and François Pottier
   Copyright (C) 2026 Zichen Zhang, Simon Oddershede Gregersen,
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

From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From pureficus.program_logic Require Import weakest_precondition.


(* ========================================================================== *)
(** * Reasoning Rules. *)

Section reasoning_rules.
  Context `{!mirisGS Σ}.
  Implicit Types (K : ectx) (W : iWorld Σ) (Ψ : iEff Σ) (Φ : val → iProp Σ).

  (* ------------------------------------------------------------------------ *)
  (** Values and Effects. *)

  Lemma ewp_ectx_value K W Ψ Φ v :
    Φ v -∗ EWP[K] (of_val v) @ W <| Ψ |> {{ Φ }}.
  Proof. iIntros "HΦ". by rewrite ewp_ectx_unfold /ewp_ectx_pre. Qed.
  Lemma ewp_ectx_value_inv K W1 W2 Ψ Φ v :
    EWP[K] of_val v @ W1, W2 <| Ψ |> {{ Φ }} =⟨W1,W2⟩=∗ Φ v.
  Proof. iIntros "HΦ". by rewrite ewp_ectx_unfold /ewp_ectx_pre. Qed.
  Lemma ewp_ectx_value_wupd K W1 W2 Ψ Φ v :
    (|=⟨W1,W2⟩=> Φ v)%I ⊢ EWP[K] of_val v @ W1,W2 <| Ψ |> {{ Φ }}.
  Proof. intros. by rewrite !ewp_ectx_unfold /ewp_ectx_pre. Qed.
  Lemma ewp_ectx_eff_eq K W1 W2 Ψ Φ v k :
    (|=⟨W1,⊥⟩=> iEff_car Ψ v (λ w,
      |=⟨⊥⟩=> ▷ (∀ K, EWP[K] fill k (Val w) @ ⊥, W2 <| Ψ |> {{ Φ }})))
      ⊣⊢ EWP[K] of_eff v k @ W1, W2 <| Ψ |> {{ Φ }}.
  Proof. by rewrite ewp_ectx_unfold /ewp_ectx_pre /=. Qed.
  Lemma ewp_ectx_eff K W1 W2 Ψ Φ v k :
    (|=⟨W1,⊥⟩=> iEff_car Ψ v (λ w,
      |=⟨⊥⟩=> ▷ (∀ K, EWP[K] fill k (Val w) @ ⊥, W2 <| Ψ |> {{ Φ }}))) -∗
    EWP[K] of_eff v k @ W1, W2 <| Ψ |> {{ Φ }}.
  Proof. rewrite ewp_ectx_eff_eq. iIntros "$". Qed.

  (* Test. *)
  Goal forall A (P : A → iProp Σ) K Φ (Ψ : iEff Σ) (v : val) x,
    (P x -∗
    EWP[K] (Eff v [])
      <| (>> x >> S! v {{ P x }}; << w << R? w {{ Φ w }}) |>
      {{ w, Φ w }})%ieff.
  Proof.
    intros A P K Φ Ψ v x.
    iIntros "HP". iApply ewp_ectx_eff.
    rewrite (iEff_tele_eq' [tele _] [tele _]) //=.
    iExists x. iFrame.
    iApply wupd_world_intro; first world_solver.
    iIntros "Hclose".
    iSplit; [done|]. iIntros (w) "HΦ". do 2 iModIntro.
    iIntros (?).
    iApply ewp_ectx_value_wupd.
    by iMod "Hclose".
  Qed.

  (* ------------------------------------------------------------------------ *)
  (** Ghost Update. *)

  (* This rule allows updating the _ghost state_. Ghost state is a standard
     technique in formal verification, usually presented under the formalism of
     _history variables_ (cf. "The Existence of Refinement Mappings" by Abadi
     and Lamport). According to the interface exposed by Iris, ghost state can
     be seen as a fictional extension of the heap, within which elements of a
     _camera_ M are stored. A user can reason about the possession of fragments
     of a _ghost cell_ and update these fragments, provided that these updates
     are _frame-preserving_. *)

  Lemma wupd_ewp_ectx {K W1} W2 W3 e Ψ Φ :
    (|=⟨W1,W2⟩=> EWP[K] e @ W2, W3 <| Ψ |> {{ Φ }}) -∗
      EWP[K] e @ W1,W3 <| Ψ |> {{ Φ }}.
  Proof.
    iIntros "H"; rewrite !ewp_ectx_unfold /ewp_ectx_pre.
      destruct (to_val e) as [ v    |] eqn:?;
    [|destruct (to_eff e) as [[v k]|] eqn:?].
    - by iMod "H".
    - by iMod "H".
    - iMod "H". by iApply "H".
  Qed.

  Lemma wupd_ewp_ectx_inv {K W1} W2 W3 e Ψ Φ :
    W2 ⊑ W1 → W2 ⊑ W3 →
      EWP[K] e @ W1,W3 <| Ψ |> {{ Φ }} -∗
        (|=⟨W1,W2⟩=> EWP[K] e @ W2, W3 <| Ψ |> {{ Φ }}).
  Proof.
    iIntros (HW1 HW3) "H"; rewrite !ewp_ectx_unfold /ewp_ectx_pre.
      destruct (to_val e) as [ v    |] eqn:?;
    [|destruct (to_eff e) as [[v k]|] eqn:?].
    - iMod "H". by iApply wupd_world_intro_subseteq.
    - iMod (wupd_world_subseteq W2) as "Hclose"; first done.
      iModIntro; by iMod "Hclose".
    - iApply wupd_world_intro; first done. iIntros "Hclose".
      iMod "Hclose". by iApply "H".
  Qed.

  (* Eliminate update modality in the postcondition. *)
  Lemma ewp_ectx_wupd {K W1} W2 W3 e Ψ Φ :
    (EWP[K] e @ W1, W2 <| Ψ |> {{ v, |=⟨W2,W3⟩=> Φ v }}) -∗
      EWP[K] e @ W1, W3 <| Ψ |> {{ Φ }}.
  Proof.
    iIntros "He".
    iLöb as "IH" forall (K W1 e).
    destruct (to_val e) as [ v         |] eqn:Heqo;
    [|destruct (to_eff e) as [(v, k)|] eqn:Heqo0].
    - rewrite !ewp_ectx_unfold /ewp_ectx_pre Heqo.
      by iMod "He".
    - rewrite -(of_to_eff _ _ _ Heqo0).
      rewrite -!ewp_ectx_eff_eq.
      iApply (iEff_mono with "[] He").
      iIntros (w) ">Hk".
      iModIntro. iNext.
      iIntros (K'). iSpecialize ("Hk" $! K').
      iApply ("IH" with "Hk").
    - rewrite !ewp_ectx_unfold /ewp_ectx_pre Heqo Heqo0.
      iIntros (n ms Len) "(HTR & Hms & Hss)".
      iMod ("He" with "[$]") as "[? | H]"; iModIntro; [by iLeft|iRight].
      iDestruct "H" as "[$ H]".
      iIntros (e₂ Hstep) "Hcred".
      iMod ("H" with "[//] Hcred") as "H". iIntros "!> !>".
      iMod "H". iModIntro.
      iDestruct "H" as "($ & $ & H)".
      by iApply "IH".
  Qed.

  Lemma ewp_ectx_wupd_inv {K W1} W2 W3 e Ψ Φ :
    W2 ⊑ W3 →
    EWP[K] e @ W1, W3 <| Ψ |> {{ Φ }} -∗
      (EWP[K] e @ W1, W2 <| Ψ |> {{ v, |=⟨W2,W3⟩=> Φ v }}).
  Proof.
    iIntros (HW) "He".
    iLöb as "IH" forall (K W1 e).
    destruct (to_val e) as [ v         |] eqn:Heqo;
    [|destruct (to_eff e) as [(v, k)|] eqn:Heqo0].
    - rewrite !ewp_ectx_unfold /ewp_ectx_pre Heqo.
      iMod "He".
      by iApply wupd_world_intro_subseteq.
    - rewrite -(of_to_eff _ _ _ Heqo0).
      rewrite -!ewp_ectx_eff_eq.
      iApply (iEff_mono with "[] He").
      iIntros (w) ">Hk".
      iModIntro. iNext.
      iIntros (K'). iSpecialize ("Hk" $! K').
      iApply ("IH" with "Hk").
    - rewrite !ewp_ectx_unfold /ewp_ectx_pre Heqo Heqo0.
      iIntros (n ms Len) "(HTR & Hms & Hss)".
      iMod ("He" with "[$]") as "[? | H]"; iModIntro; [by iLeft|iRight].
      iDestruct "H" as "[$ H]".
      iIntros (e₂ Hstep) "Hcred".
      iMod ("H" with "[//] Hcred") as "H". iIntros "!> !>".
      iMod "H". iModIntro.
      iDestruct "H" as "($ & $ & H)".
      by iApply "IH".
  Qed.

  (* ------------------------------------------------------------------------ *)
  (** Monotonicity. *)

  Lemma ewp_ectx_pers_wmono K W1 W2 Ψ Ψ' Φ e :
      EWP[K] e @ W1, W2 <| Ψ |> {{ Φ }} -∗
        (Ψ ⊑ Ψ')%ieff -∗
          EWP[K] e @ W1, W2 <| Ψ' |> {{ Φ }}.
  Proof.
      iIntros "He #HΨ".
      iLöb as "IH" forall (K W1 W2 e).
      destruct (to_val e) as [ v         |] eqn:Heqo;
    [|destruct (to_eff e) as [(v, k)|] eqn:Heqo0].
    - rewrite !ewp_ectx_unfold /ewp_ectx_pre Heqo.
      done.
    - rewrite -(of_to_eff _ _ _ Heqo0).
      rewrite -!ewp_ectx_eff_eq.
      iMod "He". iModIntro.
      iApply "HΨ".
      iApply (iEff_mono with "[] He").
      iIntros (w) "Hk".
      iMod "Hk". do 2 iModIntro.
      iIntros (K'). iSpecialize ("Hk" $! K').
      iApply ("IH" with "Hk").
    - rewrite !ewp_ectx_unfold /ewp_ectx_pre Heqo Heqo0.
      iIntros (n ms Len) "(HTR & Hms & Hss)".
      iMod ("He" with "[$]") as "[? | H]"; iModIntro; [by iLeft|iRight].
      iDestruct "H" as "[$ H]".
      iIntros (e₂ Hstep) "Hcred".
      iMod ("H" with "[//] Hcred") as "H". iIntros "!> !>".
      iMod "H". iModIntro.
      iDestruct "H" as "($ & $ & H)".
      iApply ("IH" with "H").
  Qed.

  Lemma ewp_ectx_smono_mc K W1 W1' W2 W2' Ψ Ψ' Φ Φ' e :
    W1 ⊑ W1' → W2 ⊑ W2' →
      EWP[K] e @ W1, W2 <| Ψ |> {{ Φ }} -∗
        (Ψ ⊑ Ψ')%ieff -∗ (|=⟨W2,W1⟩=> emp) -∗
          (∀ v, Φ v =⟨W1', W2'⟩=∗ Φ' v) -∗
            EWP[K] e @ W1', W2' <| Ψ' |> {{ Φ' }}.
  Proof.
      iIntros (HW1 HW2) "He #HΨ Hvs HΦ".
      iLöb as "IH" forall (K W1 W2 W1' W2' HW1 HW2 e Φ Φ').
      destruct (to_val e) as [ v         |] eqn:Heqo;
    [|destruct (to_eff e) as [(v, k)|] eqn:Heqo0].
    - rewrite !ewp_ectx_unfold /ewp_ectx_pre Heqo.
      iApply ("HΦ" with "[> -]").
      iApply (wupd_world_mono W1 _); first done.
      by iMod "He" as "$".
    - rewrite -(of_to_eff _ _ _ Heqo0).
      rewrite -!ewp_ectx_eff_eq.
      iApply "HΨ".
      iMod (wupd_world_subseteq W1) as "Hclose"; first done.
      iMod "He". iModIntro.
      iApply (monotonic_prot with "[HΦ Hvs Hclose] He").
      iIntros (w) "Hk".
      iMod "Hk".
      do 2 iModIntro.
      iIntros (K'). iSpecialize ("Hk" $! K').
      iApply (ewp_ectx_wupd ⊥).
      iDestruct (ewp_ectx_wupd_inv ⊥ with "Hk") as "Hk"; first world_solver.
      iApply ("IH" with "[] [] Hk"); [done..|].
      clear w. iIntros (w) "HΦw". iModIntro.
      iApply wupd_trans. iApply "HΦ".
      iMod "HΦw" as "$".
      iMod "Hvs".
      by iMod "Hclose".
    - rewrite !ewp_ectx_unfold /ewp_ectx_pre Heqo Heqo0.
      iIntros (n ms Len) "(HTR & Hms & Hss)".
      iMod (wupd_world_subseteq W1) as "Hclose"; first done.
      iMod ("He" with "[$]") as "[? | H]"; iModIntro; [by iLeft|iRight].
      iDestruct "H" as "[$ H]".
      iIntros (e₂ Hstep) "Hcred".
      iMod ("H" with "[//] Hcred") as "H". iIntros "!> !>".
      iMod "H". iModIntro.
      iDestruct "H" as "($ & $ & H)".
      iApply (ewp_ectx_wupd ⊥).
      iDestruct (ewp_ectx_wupd_inv ⊥ with "H") as "H"; first world_solver.
      iApply ("IH" with "[] [] H"); [done..|].
      iIntros (v) "HΦv !>".
      iApply wupd_trans.
      iApply "HΦ".
      iMod "HΦv" as "$".
      by iMod "Hvs".
  Qed.

  Corollary ewp_ectx_mono K W1 W2 Ψ Φ Φ' e :
    EWP[K] e @ W1, W2 <| Ψ |> {{ Φ }} -∗
      (∀ v, Φ v =⟨W2⟩=∗ Φ' v) -∗
        EWP[K] e @ W1, W2 <| Ψ |> {{ Φ' }}.
  Proof.
    iIntros "He HΦ".
    iApply (ewp_ectx_wupd ⊥). iApply (wupd_ewp_ectx ⊥).
    iDestruct (ewp_ectx_wupd_inv ⊥ with "He") as "He"; first world_solver.
    iDestruct (wupd_ewp_ectx_inv ⊥ with "He") as "He"; [world_solver..|].
    iMod "He". iModIntro.
    iApply (ewp_ectx_smono_mc with "He [] []"); try auto.
    - iApply iEff_le_refl.
    - iIntros (v) "Hv".
      iMod "Hv". iMod ("HΦ" with "Hv") as "Hv".
      iApply wupd_world_intro_subseteq; [world_solver|done].
  Qed.

  Corollary ewp_ectx_world_mono_mc K W1 W2 W1' W2' Ψ Φ e :
    W1 ⊑ W1' → W2 ⊑ W2' →
      EWP[K] e @ W1, W2 <| Ψ |> {{ Φ }} -∗
      (|=⟨W2,W1⟩=> emp) -∗ (|=⟨W1',W2'⟩=> emp) -∗
        EWP[K] e @ W1', W2' <| Ψ |> {{ Φ }}.
  Proof.
    iIntros (HW1 HW2) "He Hvs Hvs2".
     iApply (ewp_ectx_smono_mc with "He [] Hvs"); try auto.
    - iApply iEff_le_refl.
    - iIntros (v) "HΦ".
      by iMod "Hvs2".
  Qed.

  Corollary ewp_ectx_world_mono K W W' Ψ Φ e :
    W ⊑ W' →
      EWP[K] e @ W <| Ψ |> {{ Φ }} -∗
        EWP[K] e @ W' <| Ψ |> {{ Φ }}.
  Proof.
    iIntros (HW) "He".
    iApply (ewp_ectx_world_mono_mc with "He"); auto.
  Qed.

  Corollary ewp_ectx_prot_mono K W1 W2 Ψ Ψ' Φ e :
    (Ψ ⊑ Ψ')%ieff -∗
      EWP[K] e @ W1, W2 <| Ψ |> {{ Φ }} -∗
        EWP[K] e @ W1, W2 <| Ψ' |> {{ Φ }}.
  Proof.
    iIntros "#HΨ He".
    iApply (ewp_ectx_pers_wmono with "He"); auto.
  Qed.

  (* ------------------------------------------------------------------------ *)
  (** Frame Rule. *)

  Lemma ewp_ectx_frame_r K W1 W2 R Ψ Φ e :
    EWP[K] e @ W1, W2 <| Ψ |> {{ v, Φ v }} -∗ R -∗ EWP[K] e @ W1, W2 <| Ψ |> {{ v, Φ v ∗ R }}.
  Proof. by iIntros "He HR"; iApply (ewp_ectx_mono with "He"); iFrame; auto. Qed.

  Lemma ewp_ectx_frame_l K W1 W2 R Ψ Φ e :
    R -∗ EWP[K] e @ W1, W2 <| Ψ |> {{ v, Φ v }} -∗ EWP[K] e @ W1, W2 <| Ψ |> {{ v, R ∗ Φ v }}.
  Proof. by iIntros "HR He"; iApply (ewp_ectx_mono with "He"); iFrame; auto. Qed.

  Lemma ewp_ectx_world_frame_r K W1 W2 Wf Ψ Φ e :
    EWP[K] e @ W1, W2 <| Ψ |> {{ Φ }} -∗ EWP[K] e @ W1<+>Wf, W2<+>Wf <| Ψ |> {{ Φ }}.
  Proof.
    iIntros "He".
    iApply (wupd_ewp_ectx ⊥). iApply (ewp_ectx_wupd ⊥).
    iMod (wupd_ewp_ectx_inv ⊥ with "He") as "He"; [world_solver..|].
    iDestruct (ewp_ectx_wupd_inv ⊥ with "He") as "He"; first world_solver.
    iApply wupd_world_intro; first world_solver. iIntros "Hclose".
    iApply (ewp_ectx_mono with "He").
    iIntros (v) "H !>".
    iMod "H" as "$".
    iMod "Hclose". by rewrite left_id.
  Qed.

  Lemma ewp_ectx_world_frame_l K W1 W2 Wf Ψ Φ e :
    EWP[K] e @ W1, W2 <| Ψ |> {{ Φ }} -∗ EWP[K] e @ Wf<+>W1, Wf<+>W2 <| Ψ |> {{ Φ }}.
  Proof.
    rewrite (comm (<+>)%iworld Wf W1) (comm (<+>)%iworld Wf W2).
    apply ewp_ectx_world_frame_r.
  Qed.

  #[global] Instance is_except_0_ewp K W1 W2 e Φ Ψ :
    IsExcept0 (EWP[K] e @ W1,W2 <| Ψ |> {{ Φ }}).
  Proof.
    rewrite /IsExcept0.
    iIntros "H". iApply (wupd_ewp_ectx W1). by iMod "H".
  Qed.

  #[global] Instance elim_modal_bupd_ewp p K W1 W2 e P Φ Ψ :
    ElimModal True p false (|==> P) P
      (EWP[K] e @ W1,W2 <| Ψ |> {{ Φ }})
      (EWP[K] e @ W1,W2 <| Ψ |> {{ Φ }}).
  Proof.
    intros _.
    rewrite /ElimModal bi.intuitionistically_if_elim.
    rewrite (bupd_wupd W1) wupd_frame_r bi.wand_elim_r.
    iApply wupd_ewp_ectx.
  Qed.

  #[global] Instance elim_modal_wupd_ewp_ectx_r p K W1 W2 W3 Wr e P Φ Ψ :
    ElimModal True p false (|=⟨W1,W2⟩=> P) P
      (EWP[K] e @ W1<+>Wr,W3 <| Ψ |> {{ Φ }})
      (EWP[K] e @ W2<+>Wr,W3 <| Ψ |> {{ Φ }}).
  Proof.
    intros _.
    rewrite /ElimModal bi.intuitionistically_if_elim.
    rewrite wupd_frame_r bi.wand_elim_r.
    iIntros "H".
    iApply wupd_ewp_ectx. iMod "H". by iModIntro.
  Qed.
  #[global] Instance elim_modal_wupd_ewp_ectx_l p K W1 W2 W3 Wl e P Φ Ψ :
    ElimModal True p false (|=⟨W1,W2⟩=> P) P
      (EWP[K] e @ Wl<+>W1,W3 <| Ψ |> {{ Φ }})
      (EWP[K] e @ Wl<+>W2,W3 <| Ψ |> {{ Φ }}).
  Proof.
    intros _.
    rewrite /ElimModal bi.intuitionistically_if_elim.
    rewrite wupd_frame_r bi.wand_elim_r.
    iIntros "H".
    iApply wupd_ewp_ectx. iMod "H". by iModIntro.
  Qed.
  #[global] Instance elim_modal_wupd_ewp_ectx_b p K W1 W2 W3 Wl Wr e P Φ Ψ :
    ElimModal True p false (|=⟨W1,W2⟩=> P) P
      (EWP[K] e @ Wl<+>W1<+>Wr,W3 <| Ψ |> {{ Φ }})
      (EWP[K] e @ Wl<+>W2<+>Wr,W3 <| Ψ |> {{ Φ }}).
  Proof.
    intros _.
    rewrite /ElimModal bi.intuitionistically_if_elim.
    rewrite wupd_frame_r bi.wand_elim_r.
    iIntros "H".
    iApply wupd_ewp_ectx. iMod "H". by iModIntro.
  Qed.
  #[global] Instance elim_modal_wupd_ewp p K W1 W2 W3 e P Φ Ψ :
    ElimModal True p false (|=⟨W1,W2⟩=> P) P
      (EWP[K] e @ W1,W3 <| Ψ |> {{ Φ }})
      (EWP[K] e @ W2,W3 <| Ψ |> {{ Φ }}).
  Proof.
    intros _.
    rewrite /ElimModal bi.intuitionistically_if_elim.
    rewrite wupd_frame_r bi.wand_elim_r.
    iApply wupd_ewp_ectx.
  Qed.
  #[global] Instance elim_modal_wupd_ewp_ectx_emp p K W2 W3 Wl e P Φ Ψ :
    ElimModal True p false (|=⟨⊥,W2⟩=> P) P
      (EWP[K] e @ Wl,W3 <| Ψ |> {{ Φ }})
      (EWP[K] e @ Wl<+>W2,W3 <| Ψ |> {{ Φ }}) | 10.
  Proof.
    intros _.
    rewrite /ElimModal bi.intuitionistically_if_elim.
    rewrite wupd_frame_r bi.wand_elim_r.
    iIntros "H".
    iApply wupd_ewp_ectx. iMod "H". by iModIntro.
  Qed.

  #[global] Instance add_modal_wupd_ewp K W1 W2 e P Φ Ψ :
    AddModal (|=⟨W1⟩=> P) P (EWP[K] e @ W1, W2 <| Ψ |> {{ Φ }}).
  Proof. intros. rewrite /AddModal wupd_frame_r bi.wand_elim_r. iApply wupd_ewp_ectx. Qed.

  (* ------------------------------------------------------------------------ *)
  (** Reasoning about Pure Steps. *)

  Lemma ewp_ectx_pure_step_tr_lc' K W1 W2 e e' Ψ Φ :
    restricted_prim_step ∅ e e' →
      ▷ (TR 1 -∗ £ 1 -∗ EWP[K] e' @ W1, W2 <| Ψ |> {{ Φ }}) -∗
          EWP[K] e @ W1, W2 <| Ψ |> {{ Φ }}.
  Proof.
    intros [Hstep Hpermitted].
      destruct (to_val e) as [ v         |] eqn:He;
    [|destruct (to_eff e) as [(v, k)|] eqn:He'].
    - by specialize (val_not_prim_step' _ _   e' He).
    - by specialize (eff_not_prim_step' _ _ e' He').
    - rewrite !(ewp_ectx_unfold K W1 W2 e) /ewp_ectx_pre He He'.
      iIntros "Hewp" (n ms Len) "(HTR & Hms & Hss)".
      iMod (wupd_world_subseteq ⊥) as "Hclose"; [by world_solver|].
      iModIntro. iRight.
      iSplit; [iPureIntro; by apply (prim_step_imp_reducible _ e')|].
      iIntros (e₂ Hstep') "Hcred".
      specialize (prim_step_det _ _ Hstep _ Hstep') as ->.
      simpl. iIntros "!> !>".
      iDestruct (snapshot_latest_step with "Hss") as "$".
      { split; first by apply prim_step_fill.
        rewrite label_permitted_fill; last done.
        eapply label_permitted_weaken; last eassumption.
        set_solver. }
      iMod (TR_incr with "HTR") as "[$ HTR]".
      iModIntro.
      iMod "Hclose".
      iApply ("Hewp" with "HTR Hcred").
  Qed.

  Corollary ewp_ectx_pure_step_tr' K W1 W2 e e' Ψ Φ :
    restricted_prim_step ∅ e e' →
      ▷ (TR 1 -∗ EWP[K] e' @ W1, W2 <| Ψ |> {{ Φ }}) -∗
          EWP[K] e @ W1, W2 <| Ψ |> {{ Φ }}.
  Proof.
    iIntros (?) "Hewp".
    iApply ewp_ectx_pure_step_tr_lc'; eauto.
    iNext. iIntros "??".
    by iApply "Hewp".
  Qed.

  Corollary ewp_ectx_pure_step_lc' K W1 W2 e e' Ψ Φ :
    restricted_prim_step ∅ e e' →
      ▷ (£ 1 -∗ EWP[K] e' @ W1, W2 <| Ψ |> {{ Φ }}) -∗
          EWP[K] e @ W1, W2 <| Ψ |> {{ Φ }}.
  Proof.
    iIntros (?) "Hewp".
    iApply ewp_ectx_pure_step_tr_lc'; eauto.
    iNext. iIntros "??".
    by iApply "Hewp".
  Qed.

  Corollary ewp_ectx_pure_step_tr_lc K W1 W2 e e' Ψ Φ :
    restricted_prim_step ∅ e e' →
      (TR 1 -∗ £ 1 -∗ EWP[K] e' @ W1, W2 <| Ψ |> {{ Φ }}) -∗
          EWP[K] e @ W1, W2 <| Ψ |> {{ Φ }}.
  Proof.
    iIntros (?) "Hewp".
    iApply ewp_ectx_pure_step_tr_lc'; eauto.
  Qed.

  Corollary ewp_ectx_pure_step_tr K W1 W2 e e' Ψ Φ :
    restricted_prim_step ∅ e e' →
      (TR 1 -∗ EWP[K] e' @ W1, W2 <| Ψ |> {{ Φ }}) -∗
          EWP[K] e @ W1, W2 <| Ψ |> {{ Φ }}.
  Proof.
    iIntros (?) "Hewp".
    iApply ewp_ectx_pure_step_tr'; eauto.
  Qed.

  Corollary ewp_ectx_pure_step_lc K W1 W2 e e' Ψ Φ :
    restricted_prim_step ∅ e e' →
      (£ 1 -∗ EWP[K] e' @ W1, W2  <| Ψ |> {{ Φ }}) -∗
          EWP[K] e @ W1, W2  <| Ψ |> {{ Φ }}.
  Proof.
    iIntros (?) "Hewp".
    iApply ewp_ectx_pure_step_lc'; eauto.
  Qed.

  Corollary ewp_ectx_pure_step' K W1 W2 e e' Ψ Φ :
    restricted_prim_step ∅ e e' →
      ▷ EWP[K] e' @ W1, W2  <| Ψ |> {{ Φ }} -∗
          EWP[K] e @ W1, W2  <| Ψ |> {{ Φ }}.
  Proof.
    iIntros (?) "Hewp".
    iApply ewp_ectx_pure_step_lc'; eauto.
  Qed.

  Corollary ewp_ectx_pure_step K W1 W2 e e' Ψ Φ :
    restricted_prim_step ∅ e e' →
      EWP[K] e' @ W1, W2  <| Ψ |> {{ Φ }} -∗
        EWP[K] e @ W1, W2  <| Ψ |> {{ Φ }}.
  Proof. iIntros "% Hewp". by iApply (ewp_ectx_pure_step' with "Hewp"). Qed.

  Corollary ewp_ectx_pures' K W1 W2 e e' Ψ Φ :
    tc (restricted_prim_step ∅) e e' →
      ▷ EWP[K] e' @ W1, W2  <| Ψ |> {{ Φ }} -∗
          EWP[K] e @ W1, W2  <| Ψ |> {{ Φ }}.
  Proof.
    intros Hstep; iInduction Hstep as [|] "IH".
    - by iApply ewp_ectx_pure_step'.
    - iIntros "Hewp". iApply ewp_ectx_pure_step'; eauto. iNext. by iApply "IH".
  Qed.

  Corollary ewp_ectx_pures K W1 W2 e e' Ψ Φ :
    rtc (restricted_prim_step ∅) e e' →
      EWP[K] e' @ W1, W2  <| Ψ |> {{ Φ }} -∗
        EWP[K] e @ W1, W2  <| Ψ |> {{ Φ }}.
  Proof.
    intros Hstep; iInduction Hstep as [|] "IH".
    - by iIntros "?".
    - iIntros "Hewp". iApply ewp_ectx_pure_step; eauto. by iApply "IH".
  Qed.

  (* Combination of [ewp_ectx_eff] and [ewp_ectx_pure_step]. *)
  Lemma ewp_ectx_do_wupd K W1 W2 v Ψ Φ :
  (|=⟨W1,⊥⟩=> iEff_car Ψ v (λ r, |=⟨⊥,W2⟩=> Φ r)) -∗
    EWP[K] do: v @ W1, W2  <| Ψ |> {{ Φ }}.
  Proof.
    iIntros "HΨ". iApply ewp_ectx_pure_step.
    { split; last compute_done. apply head_prim_step. constructor. }
    iApply ewp_ectx_eff.
    iMod "HΨ". iModIntro.
    iApply (iEff_mono with "[] HΨ").
    iIntros (w) "HΦ !>!> %".
    by iApply ewp_ectx_value_wupd.
  Qed.

  Lemma ewp_ectx_do K W v Ψ Φ :
    iEff_car Ψ v Φ -∗ EWP[K] do: v @ W <| Ψ |>  {{ Φ }}.
  Proof.
    iIntros "HΨ". iApply ewp_ectx_do_wupd.
    iMod (wupd_world_subseteq ⊥) as "Hclose"; first world_solver.
    iModIntro.
    iApply (monotonic_prot with "[Hclose] HΨ").
    iIntros (w) "HΦ".
    by iMod "Hclose".
  Qed.

  Lemma ewp_ectx_pure_step_labelEn_tr_lc' Len K W1 W2 e e' Ψ Φ :
    restricted_prim_step Len e e' →
      labelEn Len -∗
      ▷ (TR 1 -∗ £ 1 -∗ labelEn Len -∗ EWP[K] e' @ W1, W2 <| Ψ |> {{ Φ }}) -∗
          EWP[K] e @ W1, W2 <| Ψ |> {{ Φ }}.
  Proof.
    intros [Hstep Hpermitted].
      destruct (to_val e) as [ v         |] eqn:He;
    [|destruct (to_eff e) as [(v, k)|] eqn:He'].
    - by specialize (val_not_prim_step' _ _   e' He).
    - by specialize (eff_not_prim_step' _ _ e' He').
    - rewrite !(ewp_ectx_unfold K W1 W2 e) /ewp_ectx_pre He He'.
      iIntros "Hen Hewp" (n ms Len') "(HTR & Hms & Hss)".
      iDestruct (snapshot_labelEn_subset with "Hss Hen") as %Hsubset.
      iMod (wupd_world_subseteq ⊥) as "Hclose"; [by world_solver|].
      iModIntro. iRight.
      iSplit; [iPureIntro; by apply (prim_step_imp_reducible _ e')|].
      iIntros (e₂ Hstep') "Hcred".
      specialize (prim_step_det _ _ Hstep _ Hstep') as ->.
      simpl. iIntros "!> !>".
      iDestruct (snapshot_latest_step with "Hss") as "$".
      { split; first by apply prim_step_fill.
        rewrite label_permitted_fill; last done.
        eapply label_permitted_weaken; last eassumption.
        set_solver. }
      iMod (TR_incr with "HTR") as "[$ HTR]".
      iModIntro.
      iMod "Hclose".
      iApply ("Hewp" with "HTR Hcred Hen").
  Qed.

  Corollary ewp_ectx_pure_step_labelEn_tr' Len K W1 W2 e e' Ψ Φ :
    restricted_prim_step Len e e' →
      labelEn Len -∗
      ▷ (TR 1 -∗ labelEn Len -∗ EWP[K] e' @ W1, W2 <| Ψ |> {{ Φ }}) -∗
          EWP[K] e @ W1, W2 <| Ψ |> {{ Φ }}.
  Proof.
    iIntros (?) "Hen Hewp".
    iApply (ewp_ectx_pure_step_labelEn_tr_lc' with "Hen"); eauto.
    iNext. iIntros "??".
    by iApply "Hewp".
  Qed.

  Corollary ewp_ectx_pure_step_labelEn_lc' Len K W1 W2 e e' Ψ Φ :
    restricted_prim_step Len e e' →
      labelEn Len -∗
      ▷ (£ 1 -∗ labelEn Len -∗ EWP[K] e' @ W1, W2 <| Ψ |> {{ Φ }}) -∗
          EWP[K] e @ W1, W2 <| Ψ |> {{ Φ }}.
  Proof.
    iIntros (?) "Hen Hewp".
    iApply (ewp_ectx_pure_step_labelEn_tr_lc' with "Hen"); eauto.
    iNext. iIntros "??".
    by iApply "Hewp".
  Qed.

  Corollary ewp_ectx_pure_step_labelEn_tr_lc Len K W1 W2 e e' Ψ Φ :
    restricted_prim_step Len e e' →
      labelEn Len -∗
      (TR 1 -∗ £ 1 -∗ labelEn Len -∗ EWP[K] e' @ W1, W2 <| Ψ |> {{ Φ }}) -∗
          EWP[K] e @ W1, W2 <| Ψ |> {{ Φ }}.
  Proof.
    iIntros (?) "Hen Hewp".
    iApply (ewp_ectx_pure_step_labelEn_tr_lc' with "Hen"); eauto.
  Qed.

  Corollary ewp_ectx_pure_step_labelEn_tr Len K W1 W2 e e' Ψ Φ :
    restricted_prim_step Len e e' →
      labelEn Len -∗
      (TR 1 -∗ labelEn Len -∗ EWP[K] e' @ W1, W2 <| Ψ |> {{ Φ }}) -∗
          EWP[K] e @ W1, W2 <| Ψ |> {{ Φ }}.
  Proof.
    iIntros (?) "Hen Hewp".
    iApply (ewp_ectx_pure_step_labelEn_tr' with "Hen"); eauto.
  Qed.

  Corollary ewp_ectx_pure_step_labelEn_lc Len K W1 W2 e e' Ψ Φ :
    restricted_prim_step Len e e' →
      labelEn Len -∗
      (£ 1 -∗ labelEn Len -∗ EWP[K] e' @ W1, W2  <| Ψ |> {{ Φ }}) -∗
          EWP[K] e @ W1, W2  <| Ψ |> {{ Φ }}.
  Proof.
    iIntros (?) "Hen Hewp".
    iApply (ewp_ectx_pure_step_labelEn_lc' with "Hen"); eauto.
  Qed.

  Corollary ewp_ectx_pure_step_labelEn' Len K W1 W2 e e' Ψ Φ :
    restricted_prim_step Len e e' →
      labelEn Len -∗
      ▷ (labelEn Len -∗ EWP[K] e' @ W1, W2  <| Ψ |> {{ Φ }}) -∗
          EWP[K] e @ W1, W2  <| Ψ |> {{ Φ }}.
  Proof.
    iIntros (?) "Hen Hewp".
    iApply (ewp_ectx_pure_step_labelEn_lc' with "Hen"); eauto.
    iIntros "!> _". done.
  Qed.

  Corollary ewp_ectx_pure_step_labelEn Len K W1 W2 e e' Ψ Φ :
    restricted_prim_step Len e e' →
      labelEn Len -∗
      (labelEn Len -∗ EWP[K] e' @ W1, W2  <| Ψ |> {{ Φ }}) -∗
        EWP[K] e @ W1, W2  <| Ψ |> {{ Φ }}.
  Proof.
    iIntros (?) "Hen Hewp".
    by iApply (ewp_ectx_pure_step_labelEn' with "Hen Hewp").
  Qed.

  Lemma ewp_ectx_label Len K W1 W2 z Ψ Φ :
    (0 < z)%Z → Z.to_pos z ∈ Len →
    labelEn Len -∗
      ▷(labelEn Len =⟨W1,W2⟩=∗ Φ #()) -∗
      EWP[K] Label #z @ W1, W2 <| Ψ |> {{ Φ }}.
  Proof.
    iIntros (Hle Hin) "Hen HΦ".
    iApply (ewp_ectx_pure_step_labelEn' with "Hen").
    { by apply restricted_prim_step_Label. }
    iIntros "!> Hen". iApply ewp_ectx_value_wupd.
    iApply ("HΦ" with "Hen").
  Qed.

  (* ------------------------------------------------------------------------ *)
  (** Bind Rule. *)

  Lemma ewp_ectx_eff_steps k `{NeutralEctx k} K W1 W2 Ψ Φ v k' :
    EWP[K] Eff v (k ++ k') @ W1, W2 <| Ψ |> {{ Φ }} -∗
      EWP[K] fill k (Eff v k') @ W1, W2 <| Ψ |> {{ Φ }}.
  Proof. apply ewp_ectx_pures, rtc_restricted_prim_step_Eff. Qed.

  Lemma ewp_ectx_bind k `{NeutralEctx k} {K W1} W2 W3 Ψ Φ e e' :
    e' = fill k e  →
      EWP[K++k] e @ W1, W2 <| Ψ |> {{ v,
        ∀ K, EWP[K] fill k (of_val v) @ W2, W3 <| Ψ |> {{ Φ }} }} ⊢
          EWP[K] e' @ W1, W3 <| Ψ |> {{ Φ }}.
  Proof.
    intros ->. iLöb as "IH" forall (K W1 W2 W3 e).
    rewrite !(ewp_ectx_unfold (K++k) W1 W2 e) /ewp_ectx_pre.
      destruct (to_val e) as [ v          |] eqn:He;
    [|destruct (to_eff e) as [(v, k')|] eqn:He'].
    - rewrite <- (of_to_val _ _ He). iIntros "H".
      rewrite wupd_forall.
      by iApply wupd_ewp_ectx.
    - iIntros "H".
      rewrite <- (of_to_eff _ _ _ He').
      iApply ewp_ectx_eff_steps.
      iApply ewp_ectx_eff.
      iApply (iEff_mono with "[] H").
      iIntros (w) ">HQ !>!>".
      rewrite fill_app.
      iIntros (K').
      iApply "IH". iApply "HQ".
    - rewrite !ewp_ectx_unfold /ewp_ectx_pre.
      rewrite (fill_not_val _ _ He) (fill_not_eff k _ He').
      iIntros "Hewp" (n ms Len) "(HTR & Hms & Hss)".
      rewrite -fill_app.
      iMod ("Hewp" $! n ms Len with "[$HTR $Hms $Hss]") as "[?|H]";
        iModIntro; [by iLeft|iRight].
      iDestruct "H" as "[% Hewp]".
      iSplit; [iPureIntro; by apply reducible_fill|].
      iIntros (e₂) "%Hstep Hcred".
      simpl in Hstep.
      destruct (Ectx_prim_step_inv k _ _ He He' Hstep) as [e' [Hstep' ->]].
      iMod ("Hewp" $! e' Hstep' with "Hcred") as "Hewp". iIntros "!> !>".
      iMod "Hewp". iModIntro.
      rewrite -fill_app.
      iDestruct "Hewp" as "($ & $ & Hewp)".
      by iApply "IH".
  Qed.

  Lemma ewp_ectx_bind' f `{NeutralFrame f} {K W1} W2 W3 Ψ Φ e e' :
    e' = fill_frame f e  →
      EWP[K++[f]] e  @ W1, W2 <| Ψ |> {{ v,
        ∀ K, EWP[K] fill_frame f (of_val v) @ W2, W3 <| Ψ |> {{ Φ }} }} ⊢
          EWP[K] e' @ W1, W3 <| Ψ |> {{ Φ }}.
  Proof. intros ->. by iApply (ewp_ectx_bind [f]). Qed.

  (* If [e] does not perform effects, then it is sound to "bind" [e]
     under an arbitrary evaluation context [k]. *)
  Lemma ewp_ectx_pure_bind k {K W1} W2 W3 Ψ Φ e e' :
    e' = fill k e  →
      EWP[K++k] e @ W1, W2 {{ v, EWP[K] fill k (of_val v) @ W2, W3 <| Ψ |> {{ Φ }} }} ⊢
        EWP[K] e' @ W1, W3 <| Ψ |> {{ Φ }}.
  Proof.
    intros ->. iLöb as "IH" forall (W1 W2 W3 e).
    rewrite !(ewp_ectx_unfold (K++k) W1 W2 e) /ewp_ectx_pre.
      destruct (to_val e) as [ v          |] eqn:He;
    [|destruct (to_eff e) as [(v, k')|] eqn:He'].
    - rewrite <- (of_to_val _ _ He).
      iIntros "H". by iApply wupd_ewp_ectx.
    - by iIntros ">HFalse".
    - rewrite !ewp_ectx_unfold /ewp_ectx_pre.
      rewrite (fill_not_val _ _ He) (fill_not_eff k _ He').
      iIntros "Hewp" (n ms Len) "(HTR & Hms & Hss)".
      rewrite -fill_app.
      iMod ("Hewp" $! n ms Len with "[$HTR $Hms $Hss]") as "[?|H]";
        iModIntro; [by iLeft|iRight].
      iDestruct "H" as "[%Hred Hewp]".
      iSplitR; [iPureIntro; by apply reducible_fill|].
      iIntros (e₂) "%Hstep Hcred".
      destruct (Ectx_prim_step_inv k _ _ He He' Hstep) as [e' [Hstep' ->]].
      iMod ("Hewp" $! e' Hstep' with "Hcred") as "Hewp". iIntros "!> !>".
      iMod "Hewp". iModIntro.
      rewrite -fill_app.
      iDestruct "Hewp" as "($ & $ & Hewp)".
      by iApply "IH".
  Qed.

  Lemma ewp_ectx_world_alloc_l K W1 W2 W3 e Ψ Φ :
    iWorld_car W1 -∗
    EWP[K] e @ W1 <+> W2, W1 <+> W3 <| Ψ |> {{ v, |=⟨W1<+>W3, W3⟩=> Φ v }} -∗
    EWP[K] e @ W2, W3 <| Ψ |> {{ Φ }}.
  Proof.
    iIntros "HW1 He".
    iMod (wupd_world_alloc_l with "HW1") as "_".
    iApply ewp_ectx_wupd.
    iApply (ewp_ectx_mono with "He").
    by iIntros (?) "H !>".
  Qed.

  Lemma ewp_ectx_world_alloc_l_pre K W1 W2 W3 e Ψ Φ :
    iWorld_car W1 -∗
    EWP[K] e @ W1 <+> W2, W3 <| Ψ |> {{ v, Φ v }} -∗
    EWP[K] e @ W2, W3 <| Ψ |> {{ Φ }}.
  Proof.
    iIntros "HW1 He".
    iMod (wupd_world_alloc_l with "HW1") as "_".
    iApply (ewp_ectx_mono with "He").
    by iIntros (?) "H !>".
  Qed.

  Lemma ewp_ectx_world_alloc_r K W1 W2 W3 e Ψ Φ :
    iWorld_car W1 -∗
    EWP[K] e @ W2 <+> W1, W3 <+> W1 <| Ψ |> {{ v, |=⟨W3 <+> W1, W3⟩=> Φ v }} -∗
    EWP[K] e @ W2, W3 <| Ψ |> {{ Φ }}.
  Proof.
    iIntros "HW1 He".
    iMod (wupd_world_alloc_r  with "HW1") as "_".
    iApply ewp_ectx_wupd.
    iApply (ewp_ectx_mono with "He").
    by iIntros (?) "H !>".
  Qed.

  Lemma ewp_ectx_world_alloc_r_pre K W1 W2 W3 e Ψ Φ :
    iWorld_car W1 -∗
    EWP[K] e @ W2 <+> W1, W3 <| Ψ |> {{ v, Φ v }} -∗
    EWP[K] e @ W2, W3 <| Ψ |> {{ Φ }}.
  Proof.
    iIntros "HW1 He".
    iMod (wupd_world_alloc_r  with "HW1") as "_".
    iApply (ewp_ectx_mono with "He").
    by iIntros (?) "H !>".
  Qed.

  (* ------------------------------------------------------------------------ *)
  (** Snapshot. *)
  Lemma ewp_ectx_snapshot_create l K W1 W2 e Ψ Φ :
    to_val e = None → to_eff e = None →
    labelEn {[l]} -∗
    (snapshot (DfracOwn 1) l (fill K e) -∗ EWP[K] e @ W1, W2 <| Ψ |> {{ Φ }}) -∗
    EWP[K] e @ W1, W2 <| Ψ |> {{ Φ }}.
  Proof.
    iIntros (Hnv Hne) "Hl◯ Hewp".
    iEval (rewrite (ewp_ectx_unfold K W1 W2 e)).
    rewrite /ewp_ectx_pre Hnv Hne.
    iIntros (n ms Len) "(HTR & Hms & Hss●)".
    iMod (snapshot_create with "Hss● Hl◯") as "[Hss● Hss◯]".
    iSpecialize ("Hewp" with "Hss◯").
    rewrite (ewp_ectx_unfold K W1 W2 e) /ewp_ectx_pre Hnv Hne.
    iApply "Hewp". iFrame.
  Qed.

  Lemma ewp_ectx_snapshot_steps dq l e0 K W1 W2 e Ψ Φ :
    to_val e = None → to_eff e = None →
    snapshot dq l e0 -∗
    (⌜rtc (restricted_prim_step (⊤∖{[l]})) e0 (fill K e)⌝ -∗ snapshot dq l e0 -∗ EWP[K] e @ W1, W2 <| Ψ |> {{ Φ }}) -∗
    EWP[K] e @ W1, W2 <| Ψ |> {{ Φ }}.
  Proof.
    iIntros (Hnv Hne) "Hss◯ Hewp".
    iEval (rewrite (ewp_ectx_unfold K W1 W2 e)).
    rewrite /ewp_ectx_pre Hnv Hne.
    iIntros (n ms Len) "(HTR & Hms & Hss●)".
    iDestruct (snapshot_steps with "Hss● Hss◯") as %Hhistory.
    iSpecialize ("Hewp" with "[//] [$]").
    rewrite (ewp_ectx_unfold K W1 W2 e) /ewp_ectx_pre Hnv Hne.
    iApply "Hewp". iFrame.
  Qed.

  Lemma ewp_ectx_snapshot_destroy l e0 K W1 W2 e Ψ Φ :
    to_val e = None → to_eff e = None →
    snapshot (DfracOwn 1) l e0 -∗
    (labelEn {[l]} -∗ EWP[K] e @ W1, W2 <| Ψ |> {{ Φ }}) -∗
    EWP[K] e @ W1, W2 <| Ψ |> {{ Φ }}.
  Proof.
    iIntros (Hnv Hne) "Hss◯ Hewp".
    iEval (rewrite (ewp_ectx_unfold K W1 W2 e)).
    rewrite /ewp_ectx_pre Hnv Hne.
    iIntros (n ms Len) "(HTR & Hms & Hss●)".
    iMod (snapshot_destroy with "Hss● Hss◯") as "[Hss● Hl◯]".
    iSpecialize ("Hewp" with "Hl◯").
    rewrite (ewp_ectx_unfold K W1 W2 e) /ewp_ectx_pre Hnv Hne.
    iApply "Hewp". iFrame.
  Qed.

  (* ------------------------------------------------------------------------ *)
  (** Time Receipt. *)
  Lemma ewp_ectx_maxsteps K W1 W2 e Ψ Φ :
    to_val e = None → to_eff e = None →
    (∀ ms, maxsteps ms -∗ EWP[K] e @ W1, W2 <| Ψ |> {{ Φ }}) -∗
    EWP[K] e @ W1, W2 <| Ψ |> {{ Φ }}.
  Proof.
    iIntros (Hnv Hne) "Hewp".
    iEval (rewrite (ewp_ectx_unfold K W1 W2 e)).
    rewrite /ewp_ectx_pre Hnv Hne.
    iIntros (n ms Len) "(HTR & #Hms & Hss)".
    iSpecialize ("Hewp" $! ms with "Hms").
    rewrite (ewp_ectx_unfold K W1 W2 e) /ewp_ectx_pre Hnv Hne.
    iApply "Hewp". iFrame "#∗".
  Qed.

  Lemma ewp_ectx_timeout K W1 W2 e Ψ Φ n :
    to_val e = None → to_eff e = None →
    maxsteps n -∗ TR n -∗ EWP[K] e @ W1, W2 <| Ψ |> {{ Φ }}.
  Proof.
    iIntros (Hnv Hne) "#Hms HTR◯".
    iEval (rewrite (ewp_ectx_unfold K W1 W2 e)).
    rewrite /ewp_ectx_pre Hnv Hne.
    iIntros (n' ms Len) "(HTR● & #Hms' & Hss)".
    iCombine "Hms Hms'" gives %<-.
    iCombine "HTR● HTR◯" gives %Hle.
    iApply wupd_world_intro; first world_solver.
    iIntros "_". iLeft. done.
  Qed.
End reasoning_rules.
