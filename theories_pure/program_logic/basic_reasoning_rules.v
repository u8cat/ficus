(* basic_reasoning_rules.v *)
(* This file is originally part of Hazel
   (program_logic/basic_reasoning_rules.v), and it has been modified for
   Ficus.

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

(* This theory introduces the basic principles that allow reasoning in terms
   of [EWP]. The most important principles in this theory are the bind rule,
   which endorses modular reasoning about the evaluation context by allowing
   one to compose specifications; and the frame rule, which endorses modular
   reasoning about the state by allowing one to derive specifications with
   a larger footprint than their original statement. *)

From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From pureficus.program_logic Require Import weakest_precondition ectx_rules.


(* ========================================================================== *)
(** * Reasoning Rules. *)

Section reasoning_rules.
  Context `{!mirisGS Σ}.
  Implicit Types (W : iWorld Σ) (Ψ : iEff Σ) (Φ : val → iProp Σ).

  (* ------------------------------------------------------------------------ *)
  (** Values and Effects. *)

  Lemma ewp_value W Ψ Φ v :
    Φ v -∗ EWP (of_val v) @ W <| Ψ |> {{ Φ }}.
  Proof. rewrite ewp_unfold. iIntros "?" (?). by iApply ewp_ectx_value. Qed.
  Lemma ewp_value_inv W1 W2 Ψ Φ v :
    EWP of_val v @ W1, W2 <| Ψ |> {{ Φ }} =⟨W1,W2⟩=∗ Φ v.
  Proof. rewrite ewp_unfold. iIntros "HΦ". iSpecialize ("HΦ" $! []). by iApply ewp_ectx_value_inv. Qed.
  Lemma ewp_value_wupd W1 W2 Ψ Φ v :
    (|=⟨W1,W2⟩=> Φ v)%I ⊢ EWP of_val v @ W1,W2 <| Ψ |> {{ Φ }}.
  Proof. rewrite ewp_unfold. iIntros "?" (?). by iApply ewp_ectx_value_wupd. Qed.
  Lemma ewp_eff W1 W2 Ψ Φ v k :
    (|=⟨W1,⊥⟩=> iEff_car Ψ v (λ w,
      |=⟨⊥⟩=> ▷ (EWP fill k (Val w) @ ⊥, W2 <| Ψ |> {{ Φ }}))) -∗
    EWP of_eff v k @ W1, W2 <| Ψ |> {{ Φ }}.
  Proof.
    rewrite ewp_unfold.
    iIntros "Hcar" (K). iApply ewp_ectx_eff.
    iApply (wupd_mono with "Hcar").
    iApply iEff_mono.
    iIntros (w) ">Hewp !>!>".
    iApply "Hewp".
  Qed.
  Lemma ewp_eff_inv W1 W2 Ψ Φ v k :
    EWP of_eff v k @ W1, W2 <| Ψ |> {{ Φ }} ⊢
    (|=⟨W1,⊥⟩=> iEff_car Ψ v (λ w,
      |=⟨⊥⟩=> ▷ (EWP fill k (Val w) @ ⊥, W2 <| Ψ |> {{ Φ }}))).
  Proof.
    rewrite ewp_unfold.
    iIntros "Hewp".
    rewrite /ewp_def (ewp_ectx_eff_eq []).
    iApply "Hewp".
  Qed.
  Lemma ewp_eff_eq W1 W2 Ψ Φ v k :
    (|=⟨W1,⊥⟩=> iEff_car Ψ v (λ w,
      |=⟨⊥⟩=> ▷ (EWP fill k (Val w) @ ⊥, W2 <| Ψ |> {{ Φ }})))
      ⊣⊢ EWP of_eff v k @ W1, W2 <| Ψ |> {{ Φ }}.
  Proof. iSplit; [iApply ewp_eff|iApply ewp_eff_inv]. Qed.

  (* Test. *)
  Goal forall A (P : A → iProp Σ) Φ (Ψ : iEff Σ) (v : val) x,
    (P x -∗
    EWP (Eff v [])
      <| (>> x >> S! v {{ P x }}; << w << R? w {{ Φ w }}) |>
      {{ w, Φ w }})%ieff.
  Proof.
    intros A P Φ Ψ v x.
    iIntros "HP". iApply ewp_eff.
    rewrite (iEff_tele_eq' [tele _] [tele _]) //=.
    iExists x. iFrame.
    iApply wupd_world_intro; first world_solver.
    iIntros "Hclose".
    iSplit; [done|]. iIntros (w) "HΦ". do 2 iModIntro.
    iApply ewp_value_wupd.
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

  Lemma wupd_ewp {W1} W2 W3 e Ψ Φ :
    (|=⟨W1,W2⟩=> EWP e @ W2, W3 <| Ψ |> {{ Φ }}) -∗
      EWP e @ W1,W3 <| Ψ |> {{ Φ }}.
  Proof.
    rewrite ewp_unfold.
    iIntros "Hewp" (K).
    iApply (wupd_ewp_ectx W2).
    iMod "Hewp". iModIntro.
    iApply "Hewp".
  Qed.

  Lemma wupd_ewp_inv {W1} W2 W3 e Ψ Φ :
    W2 ⊑ W1 → W2 ⊑ W3 →
      EWP e @ W1,W3 <| Ψ |> {{ Φ }} -∗
        (|=⟨W1,W2⟩=> EWP e @ W2, W3 <| Ψ |> {{ Φ }}).
  Proof.
    rewrite ewp_unfold.
    iIntros (HW1 HW3) "Hewp".
    iApply wupd_world_intro; first done.
    iIntros "Hclose" (K).
    iMod "Hclose".
    iApply "Hewp".
  Qed.

  (* Eliminate update modality in the postcondition. *)
  Lemma ewp_wupd {W1} W2 W3 e Ψ Φ :
    (EWP e @ W1, W2 <| Ψ |> {{ v, |=⟨W2,W3⟩=> Φ v }}) -∗
      EWP e @ W1, W3 <| Ψ |> {{ Φ }}.
  Proof. rewrite ewp_unfold. iIntros "He" (K). by iApply ewp_ectx_wupd. Qed.

  Lemma ewp_wupd_inv {W1} W2 W3 e Ψ Φ :
    W2 ⊑ W3 →
    EWP e @ W1, W3 <| Ψ |> {{ Φ }} -∗
      (EWP e @ W1, W2 <| Ψ |> {{ v, |=⟨W2,W3⟩=> Φ v }}).
  Proof. rewrite ewp_unfold. iIntros (HW) "He %K". by iApply ewp_ectx_wupd_inv. Qed.

  (* ------------------------------------------------------------------------ *)
  (** Monotonicity. *)

  Lemma ewp_pers_wmono W1 W2 Ψ Ψ' Φ e :
      EWP e @ W1, W2 <| Ψ |> {{ Φ }} -∗
        (Ψ ⊑ Ψ')%ieff -∗
          EWP e @ W1, W2 <| Ψ' |> {{ Φ }}.
  Proof. rewrite ewp_unfold. iIntros "H ? %". by iApply (ewp_ectx_pers_wmono with "[H]"). Qed.

  Lemma ewp_smono_mc W1 W1' W2 W2' Ψ Ψ' Φ Φ' e :
    W1 ⊑ W1' → W2 ⊑ W2' →
      EWP e @ W1, W2 <| Ψ |> {{ Φ }} -∗
        (Ψ ⊑ Ψ')%ieff -∗ (|=⟨W2,W1⟩=> emp) -∗
          (∀ v, Φ v =⟨W1', W2'⟩=∗ Φ' v) -∗
            EWP e @ W1', W2' <| Ψ' |> {{ Φ' }}.
  Proof.
    rewrite ewp_unfold.
    iIntros (HW1 HW2) "He #HΨ Hvs HΦ".
    iIntros (K).
    by iApply (ewp_ectx_smono_mc with "[He] [] Hvs HΦ").
  Qed.

  Corollary ewp_mono W1 W2 Ψ Φ Φ' e :
    EWP e @ W1, W2 <| Ψ |> {{ Φ }} -∗
      (∀ v, Φ v =⟨W2⟩=∗ Φ' v) -∗
        EWP e @ W1, W2 <| Ψ |> {{ Φ' }}.
  Proof.
    iIntros "He HΦ".
    iApply (ewp_wupd ⊥). iApply (wupd_ewp ⊥).
    iDestruct (ewp_wupd_inv ⊥ with "He") as "He"; first world_solver.
    iDestruct (wupd_ewp_inv ⊥ with "He") as "He"; [world_solver..|].
    iMod "He". iModIntro.
    iApply (ewp_smono_mc with "He [] []"); try auto.
    - iApply iEff_le_refl.
    - iIntros (v) "Hv".
      iMod "Hv". iMod ("HΦ" with "Hv") as "Hv".
      iApply wupd_world_intro_subseteq; [world_solver|done].
  Qed.

  Corollary ewp_world_mono_mc W1 W2 W1' W2' Ψ Φ e :
    W1 ⊑ W1' → W2 ⊑ W2' →
      EWP e @ W1, W2 <| Ψ |> {{ Φ }} -∗
      (|=⟨W2,W1⟩=> emp) -∗ (|=⟨W1',W2'⟩=> emp) -∗
        EWP e @ W1', W2' <| Ψ |> {{ Φ }}.
  Proof.
    iIntros (HW1 HW2) "He Hvs Hvs2".
     iApply (ewp_smono_mc with "He [] Hvs"); try auto.
    - iApply iEff_le_refl.
    - iIntros (v) "HΦ".
      by iMod "Hvs2".
  Qed.

  Corollary ewp_world_mono W W' Ψ Φ e :
    W ⊑ W' →
      EWP e @ W <| Ψ |> {{ Φ }} -∗
        EWP e @ W' <| Ψ |> {{ Φ }}.
  Proof.
    iIntros (HW) "He".
    iApply (ewp_world_mono_mc with "He"); auto.
  Qed.

  Corollary ewp_prot_mono W1 W2 Ψ Ψ' Φ e :
    (Ψ ⊑ Ψ')%ieff -∗
      EWP e @ W1, W2 <| Ψ |> {{ Φ }} -∗
        EWP e @ W1, W2 <| Ψ' |> {{ Φ }}.
  Proof.
    iIntros "#HΨ He".
    iApply (ewp_pers_wmono with "He"); auto.
  Qed.

  (* ------------------------------------------------------------------------ *)
  (** Frame Rule. *)

  Lemma ewp_frame_r W1 W2 R Ψ Φ e :
    EWP e @ W1, W2 <| Ψ |> {{ v, Φ v }} -∗ R -∗ EWP e @ W1, W2 <| Ψ |> {{ v, Φ v ∗ R }}.
  Proof. by iIntros "He HR"; iApply (ewp_mono with "He"); iFrame; auto. Qed.

  Lemma ewp_frame_l W1 W2 R Ψ Φ e :
    R -∗ EWP e @ W1, W2 <| Ψ |> {{ v, Φ v }} -∗ EWP e @ W1, W2 <| Ψ |> {{ v, R ∗ Φ v }}.
  Proof. by iIntros "HR He"; iApply (ewp_mono with "He"); iFrame; auto. Qed.

  Lemma ewp_world_frame_r W1 W2 Wf Ψ Φ e :
    EWP e @ W1, W2 <| Ψ |> {{ Φ }} -∗ EWP e @ W1<+>Wf, W2<+>Wf <| Ψ |> {{ Φ }}.
  Proof.
    iIntros "He".
    iApply (wupd_ewp ⊥). iApply (ewp_wupd ⊥).
    iMod (wupd_ewp_inv ⊥ with "He") as "He"; [world_solver..|].
    iDestruct (ewp_wupd_inv ⊥ with "He") as "He"; first world_solver.
    iApply wupd_world_intro; first world_solver. iIntros "Hclose".
    iApply (ewp_mono with "He").
    iIntros (v) "H !>".
    iMod "H" as "$".
    iMod "Hclose". by rewrite left_id.
  Qed.

  Lemma ewp_world_frame_l W1 W2 Wf Ψ Φ e :
    EWP e @ W1, W2 <| Ψ |> {{ Φ }} -∗ EWP e @ Wf<+>W1, Wf<+>W2 <| Ψ |> {{ Φ }}.
  Proof.
    rewrite (comm (<+>)%iworld Wf W1) (comm (<+>)%iworld Wf W2).
    apply ewp_world_frame_r.
  Qed.

  #[global] Instance is_except_0_ewp W1 W2 e Φ Ψ :
    IsExcept0 (EWP e @ W1,W2 <| Ψ |> {{ Φ }}).
  Proof.
    rewrite /IsExcept0.
    iIntros "H". iApply (wupd_ewp W1). by iMod "H".
  Qed.

  #[global] Instance elim_modal_bupd_ewp p W1 W2 e P Φ Ψ :
    ElimModal True p false (|==> P) P
      (EWP e @ W1,W2 <| Ψ |> {{ Φ }})
      (EWP e @ W1,W2 <| Ψ |> {{ Φ }}).
  Proof.
    intros _.
    rewrite /ElimModal bi.intuitionistically_if_elim.
    rewrite (bupd_wupd W1) wupd_frame_r bi.wand_elim_r.
    iApply wupd_ewp.
  Qed.

  #[global] Instance elim_modal_wupd_ewp_r p W1 W2 W3 Wr e P Φ Ψ :
    ElimModal True p false (|=⟨W1,W2⟩=> P) P
      (EWP e @ W1<+>Wr,W3 <| Ψ |> {{ Φ }})
      (EWP e @ W2<+>Wr,W3 <| Ψ |> {{ Φ }}).
  Proof.
    intros _.
    rewrite /ElimModal bi.intuitionistically_if_elim.
    rewrite wupd_frame_r bi.wand_elim_r.
    iIntros "H".
    iApply wupd_ewp. iMod "H". by iModIntro.
  Qed.
  #[global] Instance elim_modal_wupd_ewp_l p W1 W2 W3 Wl e P Φ Ψ :
    ElimModal True p false (|=⟨W1,W2⟩=> P) P
      (EWP e @ Wl<+>W1,W3 <| Ψ |> {{ Φ }})
      (EWP e @ Wl<+>W2,W3 <| Ψ |> {{ Φ }}).
  Proof.
    intros _.
    rewrite /ElimModal bi.intuitionistically_if_elim.
    rewrite wupd_frame_r bi.wand_elim_r.
    iIntros "H".
    iApply wupd_ewp. iMod "H". by iModIntro.
  Qed.
  #[global] Instance elim_modal_wupd_ewp_b p W1 W2 W3 Wl Wr e P Φ Ψ :
    ElimModal True p false (|=⟨W1,W2⟩=> P) P
      (EWP e @ Wl<+>W1<+>Wr,W3 <| Ψ |> {{ Φ }})
      (EWP e @ Wl<+>W2<+>Wr,W3 <| Ψ |> {{ Φ }}).
  Proof.
    intros _.
    rewrite /ElimModal bi.intuitionistically_if_elim.
    rewrite wupd_frame_r bi.wand_elim_r.
    iIntros "H".
    iApply wupd_ewp. iMod "H". by iModIntro.
  Qed.
  #[global] Instance elim_modal_wupd_ewp p W1 W2 W3 e P Φ Ψ :
    ElimModal True p false (|=⟨W1,W2⟩=> P) P
      (EWP e @ W1,W3 <| Ψ |> {{ Φ }})
      (EWP e @ W2,W3 <| Ψ |> {{ Φ }}).
  Proof.
    intros _.
    rewrite /ElimModal bi.intuitionistically_if_elim.
    rewrite wupd_frame_r bi.wand_elim_r.
    iApply wupd_ewp.
  Qed.
  #[global] Instance elim_modal_wupd_ewp_emp p W2 W3 Wl e P Φ Ψ :
    ElimModal True p false (|=⟨⊥,W2⟩=> P) P
      (EWP e @ Wl,W3 <| Ψ |> {{ Φ }})
      (EWP e @ Wl<+>W2,W3 <| Ψ |> {{ Φ }}) | 10.
  Proof.
    intros _.
    rewrite /ElimModal bi.intuitionistically_if_elim.
    rewrite wupd_frame_r bi.wand_elim_r.
    iIntros "H".
    iApply wupd_ewp. iMod "H". by iModIntro.
  Qed.

  #[global] Instance add_modal_wupd_ewp W1 W2 e P Φ Ψ :
    AddModal (|=⟨W1⟩=> P) P (EWP e @ W1, W2 <| Ψ |> {{ Φ }}).
  Proof. intros. rewrite /AddModal wupd_frame_r bi.wand_elim_r. iApply wupd_ewp. Qed.

  (* ------------------------------------------------------------------------ *)
  (** Reasoning about Pure Steps. *)

  Lemma ewp_pure_step_tr_lc' W1 W2 e e' Ψ Φ :
    restricted_prim_step ∅ e e' →
      ▷ (TR 1 -∗ £ 1 -∗ EWP e' @ W1, W2 <| Ψ |> {{ Φ }}) -∗
          EWP e @ W1, W2 <| Ψ |> {{ Φ }}.
  Proof.
    rewrite ewp_unfold.
    iIntros "% Hewp %".
    iApply ewp_ectx_pure_step_tr_lc'; first done.
    iIntros "!> HTR Hcred".
    iApply ("Hewp" with "HTR Hcred").
  Qed.

  Corollary ewp_pure_step_tr' W1 W2 e e' Ψ Φ :
    restricted_prim_step ∅ e e' →
      ▷ (TR 1 -∗ EWP e' @ W1, W2 <| Ψ |> {{ Φ }}) -∗
          EWP e @ W1, W2 <| Ψ |> {{ Φ }}.
  Proof.
    iIntros (?) "Hewp".
    iApply ewp_pure_step_tr_lc'; eauto.
    iNext. iIntros "??".
    by iApply "Hewp".
  Qed.

  Corollary ewp_pure_step_lc' W1 W2 e e' Ψ Φ :
    restricted_prim_step ∅ e e' →
      ▷ (£ 1 -∗ EWP e' @ W1, W2 <| Ψ |> {{ Φ }}) -∗
          EWP e @ W1, W2 <| Ψ |> {{ Φ }}.
  Proof.
    iIntros (?) "Hewp".
    iApply ewp_pure_step_tr_lc'; eauto.
    iNext. iIntros "??".
    by iApply "Hewp".
  Qed.

  Corollary ewp_pure_step_tr_lc W1 W2 e e' Ψ Φ :
    restricted_prim_step ∅ e e' →
      (TR 1 -∗ £ 1 -∗ EWP e' @ W1, W2 <| Ψ |> {{ Φ }}) -∗
          EWP e @ W1, W2 <| Ψ |> {{ Φ }}.
  Proof.
    iIntros (?) "Hewp".
    iApply ewp_pure_step_tr_lc'; eauto.
  Qed.

  Corollary ewp_pure_step_tr W1 W2 e e' Ψ Φ :
    restricted_prim_step ∅ e e' →
      (TR 1 -∗ EWP e' @ W1, W2 <| Ψ |> {{ Φ }}) -∗
          EWP e @ W1, W2 <| Ψ |> {{ Φ }}.
  Proof.
    iIntros (?) "Hewp".
    iApply ewp_pure_step_tr'; eauto.
  Qed.

  Corollary ewp_pure_step_lc W1 W2 e e' Ψ Φ :
    restricted_prim_step ∅ e e' →
      (£ 1 -∗ EWP e' @ W1, W2  <| Ψ |> {{ Φ }}) -∗
          EWP e @ W1, W2  <| Ψ |> {{ Φ }}.
  Proof.
    iIntros (?) "Hewp".
    iApply ewp_pure_step_lc'; eauto.
  Qed.

  Corollary ewp_pure_step' W1 W2 e e' Ψ Φ :
    restricted_prim_step ∅ e e' →
      ▷ EWP e' @ W1, W2  <| Ψ |> {{ Φ }} -∗
          EWP e @ W1, W2  <| Ψ |> {{ Φ }}.
  Proof.
    iIntros (?) "Hewp".
    iApply ewp_pure_step_lc'; eauto.
  Qed.

  Corollary ewp_pure_step W1 W2 e e' Ψ Φ :
    restricted_prim_step ∅ e e' →
      EWP e' @ W1, W2  <| Ψ |> {{ Φ }} -∗
        EWP e @ W1, W2  <| Ψ |> {{ Φ }}.
  Proof. iIntros "% Hewp". by iApply (ewp_pure_step' with "Hewp"). Qed.

  Corollary ewp_pures' W1 W2 e e' Ψ Φ :
    tc (restricted_prim_step ∅) e e' →
      ▷ EWP e' @ W1, W2  <| Ψ |> {{ Φ }} -∗
          EWP e @ W1, W2  <| Ψ |> {{ Φ }}.
  Proof.
    intros Hstep; iInduction Hstep as [|] "IH".
    - by iApply ewp_pure_step'.
    - iIntros "Hewp". iApply ewp_pure_step'; eauto. iNext. by iApply "IH".
  Qed.

  Corollary ewp_pures W1 W2 e e' Ψ Φ :
    rtc (restricted_prim_step ∅) e e' →
      EWP e' @ W1, W2  <| Ψ |> {{ Φ }} -∗
        EWP e @ W1, W2  <| Ψ |> {{ Φ }}.
  Proof.
    intros Hstep; iInduction Hstep as [|] "IH".
    - by iIntros "?".
    - iIntros "Hewp". iApply ewp_pure_step; eauto. by iApply "IH".
  Qed.

  (* Combination of [ewp_eff] and [ewp_pure_step]. *)
  Lemma ewp_do_wupd W1 W2 v Ψ Φ :
  (|=⟨W1,⊥⟩=> iEff_car Ψ v (λ r, |=⟨⊥,W2⟩=> Φ r)) -∗
    EWP do: v @ W1, W2  <| Ψ |> {{ Φ }}.
  Proof.
    iIntros "HΨ". iApply ewp_pure_step.
    { split; last compute_done. apply head_prim_step. constructor. }
    iApply ewp_eff.
    iMod "HΨ". iModIntro.
    iApply (iEff_mono with "[] HΨ").
    iIntros (w) "HΦ !>".
    by iApply ewp_value_wupd.
  Qed.

  Lemma ewp_do W v Ψ Φ :
    iEff_car Ψ v Φ -∗ EWP do: v @ W <| Ψ |>  {{ Φ }}.
  Proof.
    iIntros "HΨ". iApply ewp_do_wupd.
    iMod (wupd_world_subseteq ⊥) as "Hclose"; first world_solver.
    iModIntro.
    iApply (monotonic_prot with "[Hclose] HΨ").
    iIntros (w) "HΦ".
    by iMod "Hclose".
  Qed.

  Lemma ewp_pure_step_labelEn_tr_lc' Len W1 W2 e e' Ψ Φ :
    restricted_prim_step Len e e' →
      labelEn Len -∗
      ▷ (TR 1 -∗ £ 1 -∗ labelEn Len -∗ EWP e' @ W1, W2 <| Ψ |> {{ Φ }}) -∗
          EWP e @ W1, W2 <| Ψ |> {{ Φ }}.
  Proof.
    rewrite ewp_unfold.
    iIntros "% Hl Hewp %".
    iApply (ewp_ectx_pure_step_labelEn_tr_lc' with "Hl"); first done.
    iIntros "!> HTR Hcred Hl".
    iApply ("Hewp" with "HTR Hcred Hl").
  Qed.

  Corollary ewp_pure_step_labelEn_tr' Len W1 W2 e e' Ψ Φ :
    restricted_prim_step Len e e' →
      labelEn Len -∗
      ▷ (TR 1 -∗ labelEn Len -∗ EWP e' @ W1, W2 <| Ψ |> {{ Φ }}) -∗
          EWP e @ W1, W2 <| Ψ |> {{ Φ }}.
  Proof.
    iIntros (?) "Hen Hewp".
    iApply (ewp_pure_step_labelEn_tr_lc' with "Hen"); eauto.
    iNext. iIntros "??".
    by iApply "Hewp".
  Qed.

  Corollary ewp_pure_step_labelEn_lc' Len W1 W2 e e' Ψ Φ :
    restricted_prim_step Len e e' →
      labelEn Len -∗
      ▷ (£ 1 -∗ labelEn Len -∗ EWP e' @ W1, W2 <| Ψ |> {{ Φ }}) -∗
          EWP e @ W1, W2 <| Ψ |> {{ Φ }}.
  Proof.
    iIntros (?) "Hen Hewp".
    iApply (ewp_pure_step_labelEn_tr_lc' with "Hen"); eauto.
    iNext. iIntros "??".
    by iApply "Hewp".
  Qed.

  Corollary ewp_pure_step_labelEn_tr_lc Len W1 W2 e e' Ψ Φ :
    restricted_prim_step Len e e' →
      labelEn Len -∗
      (TR 1 -∗ £ 1 -∗ labelEn Len -∗ EWP e' @ W1, W2 <| Ψ |> {{ Φ }}) -∗
          EWP e @ W1, W2 <| Ψ |> {{ Φ }}.
  Proof.
    iIntros (?) "Hen Hewp".
    iApply (ewp_pure_step_labelEn_tr_lc' with "Hen"); eauto.
  Qed.

  Corollary ewp_pure_step_labelEn_tr Len W1 W2 e e' Ψ Φ :
    restricted_prim_step Len e e' →
      labelEn Len -∗
      (TR 1 -∗ labelEn Len -∗ EWP e' @ W1, W2 <| Ψ |> {{ Φ }}) -∗
          EWP e @ W1, W2 <| Ψ |> {{ Φ }}.
  Proof.
    iIntros (?) "Hen Hewp".
    iApply (ewp_pure_step_labelEn_tr' with "Hen"); eauto.
  Qed.

  Corollary ewp_pure_step_labelEn_lc Len W1 W2 e e' Ψ Φ :
    restricted_prim_step Len e e' →
      labelEn Len -∗
      (£ 1 -∗ labelEn Len -∗ EWP e' @ W1, W2  <| Ψ |> {{ Φ }}) -∗
          EWP e @ W1, W2  <| Ψ |> {{ Φ }}.
  Proof.
    iIntros (?) "Hen Hewp".
    iApply (ewp_pure_step_labelEn_lc' with "Hen"); eauto.
  Qed.

  Corollary ewp_pure_step_labelEn' Len W1 W2 e e' Ψ Φ :
    restricted_prim_step Len e e' →
      labelEn Len -∗
      ▷ (labelEn Len -∗ EWP e' @ W1, W2  <| Ψ |> {{ Φ }}) -∗
          EWP e @ W1, W2  <| Ψ |> {{ Φ }}.
  Proof.
    iIntros (?) "Hen Hewp".
    iApply (ewp_pure_step_labelEn_lc' with "Hen"); eauto.
    iIntros "!> _". done.
  Qed.

  Corollary ewp_pure_step_labelEn Len W1 W2 e e' Ψ Φ :
    restricted_prim_step Len e e' →
      labelEn Len -∗
      (labelEn Len -∗ EWP e' @ W1, W2  <| Ψ |> {{ Φ }}) -∗
        EWP e @ W1, W2  <| Ψ |> {{ Φ }}.
  Proof.
    iIntros (?) "Hen Hewp".
    by iApply (ewp_pure_step_labelEn' with "Hen Hewp").
  Qed.

  Lemma ewp_label Len W1 W2 z Ψ Φ :
    (0 < z)%Z → Z.to_pos z ∈ Len →
    labelEn Len -∗
      ▷(labelEn Len =⟨W1,W2⟩=∗ Φ #()) -∗
      EWP Label #z @ W1, W2 <| Ψ |> {{ Φ }}.
  Proof.
    iIntros (Hle Hin) "Hen HΦ".
    iApply (ewp_pure_step_labelEn' with "Hen").
    { by apply restricted_prim_step_Label. }
    iIntros "!> Hen". iApply ewp_value_wupd.
    iApply ("HΦ" with "Hen").
  Qed.

  (* ------------------------------------------------------------------------ *)
  (** Bind Rule. *)

  Lemma ewp_eff_steps k `{NeutralEctx k} W1 W2 Ψ Φ v k' :
    EWP Eff v (k ++ k') @ W1, W2 <| Ψ |> {{ Φ }} -∗
      EWP fill k (Eff v k') @ W1, W2 <| Ψ |> {{ Φ }}.
  Proof. apply ewp_pures, rtc_restricted_prim_step_Eff. Qed.

  Lemma ewp_bind k `{NeutralEctx k} {W1} W2 W3 Ψ Φ e e' :
    e' = fill k e  →
      EWP e @ W1, W2 <| Ψ |> {{ v,
        EWP fill k (of_val v) @ W2, W3 <| Ψ |> {{ Φ }} }} ⊢
          EWP e' @ W1, W3 <| Ψ |> {{ Φ }}.
  Proof.
    rewrite ewp_unfold.
    iIntros (->) "Hewp %K".
    iApply ewp_ectx_bind; first reflexivity.
    iSpecialize ("Hewp" $! (K++k)).
    iApply (ewp_ectx_mono with "Hewp").
    iIntros (v) "Hewp !>".
    iApply "Hewp".
  Qed.

  Lemma ewp_bind' f `{NeutralFrame f} {W1} W2 W3 Ψ Φ e e' :
    e' = fill_frame f e  →
      EWP e  @ W1, W2 <| Ψ |> {{ v,
        EWP fill_frame f (of_val v) @ W2, W3 <| Ψ |> {{ Φ }} }} ⊢
          EWP e' @ W1, W3 <| Ψ |> {{ Φ }}.
  Proof. intros ->. by iApply (ewp_bind [f]). Qed.

  (* If [e] does not perform effects, then it is sound to "bind" [e]
     under an arbitrary evaluation context [k]. *)
  Lemma ewp_pure_bind k {W1} W2 W3 Ψ Φ e e' :
    e' = fill k e  →
      EWP e @ W1, W2 {{ v, EWP fill k (of_val v) @ W2, W3 <| Ψ |> {{ Φ }} }} ⊢
        EWP e' @ W1, W3 <| Ψ |> {{ Φ }}.
  Proof.
    rewrite ewp_unfold.
    iIntros (->) "Hewp %K".
    iApply ewp_ectx_pure_bind; first reflexivity.
    iSpecialize ("Hewp" $! (K++k)).
    iApply (ewp_ectx_mono with "Hewp").
    iIntros (v) "Hewp !>".
    iApply "Hewp".
  Qed.

  Lemma ewp_world_alloc_l W1 W2 W3 e Ψ Φ :
    iWorld_car W1 -∗
    EWP e @ W1 <+> W2, W1 <+> W3 <| Ψ |> {{ v, |=⟨W1<+>W3, W3⟩=> Φ v }} -∗
    EWP e @ W2, W3 <| Ψ |> {{ Φ }}.
  Proof.
    iIntros "HW1 He".
    iMod (wupd_world_alloc_l with "HW1") as "_".
    iApply ewp_wupd.
    iApply (ewp_mono with "He").
    by iIntros (?) "H !>".
  Qed.

  Lemma ewp_world_alloc_l_pre W1 W2 W3 e Ψ Φ :
    iWorld_car W1 -∗
    EWP e @ W1 <+> W2, W3 <| Ψ |> {{ v, Φ v }} -∗
    EWP e @ W2, W3 <| Ψ |> {{ Φ }}.
  Proof.
    iIntros "HW1 He".
    iMod (wupd_world_alloc_l with "HW1") as "_".
    iApply (ewp_mono with "He").
    by iIntros (?) "H !>".
  Qed.

  Lemma ewp_world_alloc_r W1 W2 W3 e Ψ Φ :
    iWorld_car W1 -∗
    EWP e @ W2 <+> W1, W3 <+> W1 <| Ψ |> {{ v, |=⟨W3 <+> W1, W3⟩=> Φ v }} -∗
    EWP e @ W2, W3 <| Ψ |> {{ Φ }}.
  Proof.
    iIntros "HW1 He".
    iMod (wupd_world_alloc_r  with "HW1") as "_".
    iApply ewp_wupd.
    iApply (ewp_mono with "He").
    by iIntros (?) "H !>".
  Qed.

  Lemma ewp_world_alloc_r_pre W1 W2 W3 e Ψ Φ :
    iWorld_car W1 -∗
    EWP e @ W2 <+> W1, W3 <| Ψ |> {{ v, Φ v }} -∗
    EWP e @ W2, W3 <| Ψ |> {{ Φ }}.
  Proof.
    iIntros "HW1 He".
    iMod (wupd_world_alloc_r  with "HW1") as "_".
    iApply (ewp_mono with "He").
    by iIntros (?) "H !>".
  Qed.

  (* ------------------------------------------------------------------------ *)
  (** Snapshot. *)
  Lemma ewp_snapshot_create l W1 W2 e Ψ Φ :
    to_val e = None → to_eff e = None →
    labelEn {[l]} -∗
    (∀ K, snapshot (DfracOwn 1) l (fill K e) -∗ EWP e @ W1, W2 <| Ψ |> {{ Φ }}) -∗
    EWP e @ W1, W2 <| Ψ |> {{ Φ }}.
  Proof.
    rewrite ewp_unfold.
    iIntros (??) "Hl Hewp %".
    iApply (ewp_ectx_snapshot_create with "Hl"); [done..|].
    iIntros "Hss".
    iApply ("Hewp" with "Hss").
  Qed.

  Lemma ewp_snapshot_steps dq l e0 W1 W2 e Ψ Φ :
    to_val e = None → to_eff e = None →
    snapshot dq l e0 -∗
    (∀ K, ⌜rtc (restricted_prim_step (⊤∖{[l]})) e0 (fill K e)⌝ -∗ snapshot dq l e0 -∗ EWP e @ W1, W2 <| Ψ |> {{ Φ }}) -∗
    EWP e @ W1, W2 <| Ψ |> {{ Φ }}.
  Proof.
    rewrite ewp_unfold.
    iIntros (??) "Hss Hewp %".
    iApply (ewp_ectx_snapshot_steps with "Hss"); [done..|].
    iIntros "Hsteps Hss".
    iApply ("Hewp" with "Hsteps Hss").
  Qed.

  Lemma ewp_snapshot_destroy l e0 W1 W2 e Ψ Φ :
    to_val e = None → to_eff e = None →
    snapshot (DfracOwn 1) l e0 -∗
    (labelEn {[l]} -∗ EWP e @ W1, W2 <| Ψ |> {{ Φ }}) -∗
    EWP e @ W1, W2 <| Ψ |> {{ Φ }}.
  Proof.
    rewrite ewp_unfold.
    iIntros (??) "Hss Hewp %".
    iApply (ewp_ectx_snapshot_destroy with "Hss"); [done..|].
    iIntros "Hl".
    iApply ("Hewp" with "Hl").
  Qed.

  (* ------------------------------------------------------------------------ *)
  (** Time Receipt. *)
  Lemma ewp_maxsteps W1 W2 e Ψ Φ :
    to_val e = None → to_eff e = None →
    (∀ ms, maxsteps ms -∗ EWP e @ W1, W2 <| Ψ |> {{ Φ }}) -∗
    EWP e @ W1, W2 <| Ψ |> {{ Φ }}.
  Proof.
    rewrite ewp_unfold.
    iIntros (??) "Hewp %".
    iApply ewp_ectx_maxsteps; [done..|].
    iIntros (ms) "Hms".
    iApply ("Hewp" with "Hms").
  Qed.

  Lemma ewp_timeout W1 W2 e Ψ Φ n :
    to_val e = None → to_eff e = None →
    maxsteps n -∗ TR n -∗ EWP e @ W1, W2 <| Ψ |> {{ Φ }}.
  Proof.
    rewrite ewp_unfold.
    iIntros (??) "Hms HTR %".
    by iApply (ewp_ectx_timeout with "Hms HTR").
  Qed.

  (* ------------------------------------------------------------------------ *)
  (** Converting between ewp_ectx and ewp. *)
  Lemma ewp_ectx_freeze W1 W2 e Ψ Φ :
    (∀ K, EWP[K] e @ W1, W2 <|Ψ|> {{Φ}}) -∗
    EWP e @ W1, W2 <|Ψ|> {{Φ}}.
  Proof. rewrite ewp_unfold /ewp_pre. auto. Qed.

  Lemma ewp_ectx_unfreeze K W1 W2 e Ψ Φ :
    EWP e @ W1, W2 <|Ψ|> {{Φ}} -∗
    EWP[K] e @ W1, W2 <|Ψ|> {{Φ}}.
  Proof. rewrite ewp_unfold /ewp_pre. auto. Qed.
End reasoning_rules.
