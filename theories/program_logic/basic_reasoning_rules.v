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
From ficus.program_logic Require Import weakest_precondition.


(* ========================================================================== *)
(** * Reasoning Rules. *)

Section reasoning_rules.
  Context `{!mirisGS peff_lang Σ}.
  Implicit Types (W : iWorld Σ) (Ψ : iEff Σ) (Φ : val → iProp Σ).

  (* ------------------------------------------------------------------------ *)
  (** Values and Effects. *)

  Lemma ewp_value W v Ψ Φ :
    Φ v -∗ EWP (of_val v) @ W <| Ψ |> {{ Φ }}.
  Proof. iIntros "HΦ". by rewrite ewp_unfold /ewp_pre. Qed.
  Lemma ewp_value_eq W1 W2 v Ψ Φ :
    (|=⟨W1,W2⟩=> Φ v)%I ⊣⊢ EWP of_val v @ W1,W2 <| Ψ |> {{ Φ }}.
  Proof. intros. by rewrite !ewp_unfold /ewp_pre. Qed.
  Lemma ewp_value_inv W1 W2 v Ψ Φ :
    EWP of_val v @ W1, W2 <| Ψ |> {{ Φ }} =⟨W1,W2⟩=∗ Φ v.
  Proof. iIntros "HΦ". by rewrite ewp_unfold /ewp_pre. Qed.
  Lemma ewp_value_wupd W1 W2 v Ψ Φ :
    (|=⟨W1,W2⟩=> Φ v)%I ⊢ EWP of_val v @ W1,W2 <| Ψ |> {{ Φ }}.
  Proof. intros. by rewrite !ewp_unfold /ewp_pre. Qed.
  Lemma ewp_eff_eq W1 W2 v k Ψ Φ :
    (|=⟨W1,⊥⟩=> iEff_car Ψ v (λ w,
      |=⟨⊥⟩=> ▷?(if k is [] then false else true) (EWP fill k (Val w) @ ⊥, W2 <| Ψ |> {{ Φ }})))
      ⊣⊢ EWP of_eff v k @ W1, W2 <| Ψ |> {{ Φ }}.
  Proof.
    rewrite ewp_unfold /ewp_pre /=. destruct k; last done.
    simpl. f_equiv. f_equiv => w. rewrite -ewp_value_eq. iSplit.
    - by iIntros ">$".
    - by iIntros "$".
  Qed.
  Lemma ewp_eff W1 W2 v k Ψ Φ :
    (|=⟨W1,⊥⟩=> iEff_car Ψ v (λ w,
      |=⟨⊥⟩=> ▷?(if k is [] then false else true) (EWP fill k (Val w) @ ⊥, W2 <| Ψ |> {{ Φ }}))) -∗
    EWP of_eff v k @ W1, W2 <| Ψ |> {{ Φ }}.
  Proof. rewrite ewp_eff_eq. iIntros "$". Qed.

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
    iSplit; [done|]. iIntros (w) "HΦ". iModIntro.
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
    (|=⟨W1,W2⟩=> EWP e @ W2, W3 <| Ψ |> {{ Φ }}) ⊢
      EWP e @ W1,W3 <| Ψ |> {{ Φ }}.
  Proof.
    iIntros "H"; rewrite !ewp_unfold /ewp_pre.
      destruct (to_val e) as [ v    |] eqn:?;
    [|destruct (to_eff e) as [[v [|ki k]]|] eqn:?].
    - by iMod "H".
    - by iMod "H".
    - by iMod "H".
    - iMod "H". by iApply "H".
  Qed.

  Lemma wupd_ewp_inv {W1} W2 W3 e Ψ Φ :
    W2 ⊑ W1 → W2 ⊑ W3 →
      EWP e @ W1,W3 <| Ψ |> {{ Φ }} ⊢
        (|=⟨W1,W2⟩=> EWP e @ W2, W3 <| Ψ |> {{ Φ }}).
  Proof.
    iIntros (HW1 HW3) "H"; rewrite !ewp_unfold /ewp_pre.
      destruct (to_val e) as [ v    |] eqn:?;
    [|destruct (to_eff e) as [[v [|ki k]]|] eqn:?].
    - iMod "H". by iApply wupd_world_intro_subseteq.
    - iMod (wupd_world_subseteq W2) as "Hclose"; first done.
      iModIntro; by iMod "Hclose".
    - iMod (wupd_world_subseteq W2) as "Hclose"; first done.
      iModIntro; by iMod "Hclose".
    - iApply wupd_world_intro; first done. iIntros "Hclose".
      iMod "Hclose". by iApply "H".
  Qed.

  (* Eliminate update modality in the postcondition. *)
  Lemma ewp_wupd {W1} W2 W3 e Ψ Φ :
    (EWP e @ W1, W2 <| Ψ |> {{ v, |=⟨W2,W3⟩=> Φ v }}) ⊢
    EWP e @ W1, W3 <| Ψ |> {{ Φ }}.
  Proof.
    iIntros "He".
    iLöb as "IH" forall (W1 e).
    destruct (to_val e) as [ v         |] eqn:Heqo;
    [|destruct (to_eff e) as [(v, [|ki k])|] eqn:Heqo0].
    - rewrite !ewp_unfold /ewp_pre Heqo.
      by iMod "He".
    - rewrite -(of_to_eff _ _ _ Heqo0).
      rewrite -!ewp_eff_eq.
      iApply (iEff_mono with "[] He").
      iIntros (w) ">He". iModIntro. simpl.
      rewrite -!ewp_value_eq.
      by iMod "He".
    - rewrite -(of_to_eff _ _ _ Heqo0).
      rewrite -!ewp_eff_eq.
      iApply (iEff_mono with "[] He").
      iIntros (w) ">Hk"; by iApply ("IH" with "Hk").
    - rewrite !ewp_unfold /ewp_pre Heqo Heqo0.
      iIntros (σ₁ ns k ks nt) "Hσ".
      iMod ("He" with "[$]") as "[$ H]".
      iModIntro. iIntros (e₂ σ₂ Hstep) "Hcred".
      iMod ("H" with "[//] Hcred") as "H". iIntros "!> !>".
      iMod "H". iModIntro.
      iApply (step_wupdN_wand with "[H]"); first by iApply "H".
      iIntros "($ & H)".
      by iApply "IH".
  Qed.

  Lemma ewp_wupd_inv {W1} W2 W3 e Ψ Φ :
    W2 ⊑ W3 →
    EWP e @ W1, W3 <| Ψ |> {{ Φ }} ⊢
      (EWP e @ W1, W2 <| Ψ |> {{ v, |=⟨W2,W3⟩=> Φ v }}).
  Proof.
    iIntros (HW) "He".
    iLöb as "IH" forall (W1 e).
    destruct (to_val e) as [ v         |] eqn:Heqo;
    [|destruct (to_eff e) as [(v, [|ki k])|] eqn:Heqo0].
    - rewrite !ewp_unfold /ewp_pre Heqo.
      iMod "He".
      by iApply wupd_world_intro_subseteq.
    - rewrite -(of_to_eff _ _ _ Heqo0).
      rewrite -!ewp_eff_eq.
      iApply (iEff_mono with "[] He").
      iIntros (w) ">He". iModIntro. simpl.
      rewrite -!ewp_value_eq.
      iMod "He".
      by iApply wupd_world_intro_subseteq.
    - rewrite -(of_to_eff _ _ _ Heqo0).
      rewrite -!ewp_eff_eq.
      iApply (iEff_mono with "[] He").
      iIntros (w) ">Hk"; by iApply ("IH" with "Hk").
    - rewrite !ewp_unfold /ewp_pre Heqo Heqo0.
      iIntros (σ₁ ns k ks nt) "Hσ".
      iMod ("He" with "[$]") as "[$ H]".
      iModIntro. iIntros (e₂ σ₂ Hstep) "Hcred".
      iMod ("H" with "[//] Hcred") as "H". iIntros "!> !>".
      iMod "H". iModIntro.
      iApply (step_wupdN_wand with "[H]"); first by iApply "H".
      iIntros "($ & H)".
      by iApply "IH".
  Qed.

  (* ------------------------------------------------------------------------ *)
  (** Monotonicity. *)

  Lemma ewp_pers_wmono W1 W2 e Ψ Ψ' Φ :
      EWP e @ W1, W2 <| Ψ |> {{ Φ }} -∗
        (Ψ ⊑ Ψ')%ieff -∗
          EWP e @ W1, W2 <| Ψ' |> {{ Φ }}.
  Proof.
      iIntros "He #HΨ".
      iLöb as "IH" forall (W1 W2 e).
      destruct (to_val e) as [ v         |] eqn:Heqo;
    [|destruct (to_eff e) as [(v, [|ki k])|] eqn:Heqo0].
    - rewrite !ewp_unfold /ewp_pre Heqo.
      done.
    - rewrite -(of_to_eff _ _ _ Heqo0).
      rewrite -!ewp_eff_eq.
      iMod "He". iModIntro.
      iApply "HΨ".
      iApply (iEff_mono with "[] He").
      iIntros (w) ">Hk". iModIntro. simpl.
      rewrite -!ewp_value_eq.
      done.
    - rewrite -(of_to_eff _ _ _ Heqo0).
      rewrite -!ewp_eff_eq.
      iMod "He". iModIntro.
      iApply "HΨ".
      iApply (iEff_mono with "[] He").
      iIntros (w) "Hk".
      iMod "Hk". do 2 iModIntro. by iApply ("IH" with "Hk").
    - rewrite !ewp_unfold /ewp_pre Heqo Heqo0.
      iIntros (σ₁ ns k ks nt) "Hσ".
      iMod ("He" with "[$]") as "[$ H]".
      iModIntro. iIntros (e₂ σ₂ Hstep) "Hcred".
      iMod ("H" with "[//] Hcred") as "H". iIntros "!> !>".
      iMod "H". iModIntro.
      iApply (step_wupdN_wand with "[H]"); first done.
      iIntros "($ & H)".
      iApply ("IH" with "H").
  Qed.

  Lemma ewp_smono_mc W1 W1' W2 W2' e Ψ Ψ' Φ Φ' :
    W1 ⊑ W1' → W2 ⊑ W2' →
      EWP e @ W1, W2 <| Ψ |> {{ Φ }} -∗
        (Ψ ⊑ Ψ')%ieff -∗ (|=⟨W2,W1⟩=> emp) -∗
          (∀ v, Φ v =⟨W1', W2'⟩=∗ Φ' v) -∗
            EWP e @ W1', W2' <| Ψ' |> {{ Φ' }}.
  Proof.
      iIntros (HW1 HW2) "He #HΨ Hvs HΦ".
      iLöb as "IH" forall (W1 W2 W1' W2' HW1 HW2 e Φ Φ').
      destruct (to_val e) as [ v         |] eqn:Heqo;
    [|destruct (to_eff e) as [(v, [|ki k])|] eqn:Heqo0].
    - rewrite !ewp_unfold /ewp_pre Heqo.
      iApply ("HΦ" with "[> -]").
      iApply (wupd_world_mono W1 _); first done.
      by iMod "He" as "$".
    - rewrite -(of_to_eff _ _ _ Heqo0).
      rewrite -!ewp_eff_eq.
      iApply "HΨ".
      iMod (wupd_world_subseteq W1) as "Hclose"; first done.
      iMod "He". iModIntro.
      iApply (monotonic_prot with "[HΦ Hvs Hclose] He").
      iIntros (w) ">Hk". iModIntro. simpl.
      rewrite -!ewp_value_eq.
      iMod "Hk". iMod "Hvs". iMod "Hclose". by iApply "HΦ".
    - rewrite -(of_to_eff _ _ _ Heqo0).
      rewrite -!ewp_eff_eq.
      iApply "HΨ".
      iMod (wupd_world_subseteq W1) as "Hclose"; first done.
      iMod "He". iModIntro.
      iApply (monotonic_prot with "[HΦ Hvs Hclose] He").
      iIntros (w) "Hk".
      iMod "Hk".
      do 2 iModIntro.
      iApply (ewp_wupd ⊥).
      iDestruct (ewp_wupd_inv ⊥ with "Hk") as "Hk"; first world_solver.
      iApply ("IH" with "[] [] Hk"); [done..|].
      clear w. iIntros (w) "HΦw". iModIntro.
      iApply wupd_trans. iApply "HΦ".
      iMod "HΦw" as "$".
      iMod "Hvs".
      by iMod "Hclose".
    - rewrite !ewp_unfold /ewp_pre Heqo Heqo0.
      iIntros (σ₁ ns k ks nt) "Hσ".
      iMod (wupd_world_subseteq W1) as "Hclose"; first done.
      iMod ("He" with "[$]") as "[$ H]".
      iModIntro. iIntros (e₂ σ₂ Hstep) "Hcred".
      iMod ("H" with "[//] Hcred") as "H". iIntros "!> !>".
      iMod "H". iModIntro.
      iApply (step_wupdN_wand with "[H]"); first done.
      iIntros "($ & H)".
      iApply (ewp_wupd ⊥).
      iDestruct (ewp_wupd_inv ⊥ with "H") as "H"; first world_solver.
      iApply ("IH" with "[] [] H"); [done..|].
      iIntros (v) "HΦv !>".
      iApply wupd_trans.
      iApply "HΦ".
      iMod "HΦv" as "$".
      by iMod "Hvs".
  Qed.

  Corollary ewp_vs W1 W2 e Ψ Φ Φ' :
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

  Corollary ewp_world_mono_mc W1 W2 W1' W2' e Ψ Φ :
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

  Corollary ewp_world_mono W W' e Ψ Φ :
    W ⊑ W' →
      EWP e @ W <| Ψ |> {{ Φ }} -∗
        EWP e @ W' <| Ψ |> {{ Φ }}.
  Proof.
    iIntros (HW) "He".
    iApply (ewp_world_mono_mc with "He"); auto.
  Qed.

  Corollary ewp_prot_mono W1 W2 e Ψ Ψ' Φ :
    (Ψ ⊑ Ψ')%ieff -∗
      EWP e @ W1, W2 <| Ψ |> {{ Φ }} -∗
        EWP e @ W1, W2 <| Ψ' |> {{ Φ }}.
  Proof.
    iIntros "#HΨ He".
    iApply (ewp_pers_wmono with "He"); auto.
  Qed.

  Lemma ewp_step_wupd {W1} W2 W3 {W4 e} P Ψ Φ :
    TCEq (to_val e) None → TCEq (to_eff e) None →
    (|=⟨W1,W2⟩=> ▷ (|=⟨W3,W4⟩=> P)) -∗
    EWP e @ W2,W3 <| Ψ |> {{ v, P =⟨W4⟩=∗ Φ v }} -∗
    EWP e @ W1,W4 <| Ψ |> {{ Φ }}.
  Proof.
    iIntros (Hnot_val Hnot_eff) "HP He".
    destruct (to_val e) as [ v         |] eqn:Heqo;
    [|destruct (to_eff e) as [(v, k)|] eqn:Heqo0].
    - assert (HFalse: Some v = None).
      { by destruct Hnot_val. }
      discriminate HFalse.
    - assert (HFalse: Some (v,k) = None).
      { by destruct Hnot_eff. }
      discriminate HFalse.
    - rewrite !ewp_unfold /ewp_pre Heqo Heqo0.
      iIntros (σ₁ ns k ks nt) "Hσ".
      iMod "HP".
      iMod ("He" with "[$]") as "[$ H]".
      iModIntro. iIntros (e₂ σ₂ Hstep) "Hcred".
      iMod ("H" with "[//] Hcred") as "H". iIntros "!> !>".
      iMod "H". iModIntro.
      iApply (step_wupdN_wand with "[H]"); first done.
      iIntros "($ & H)".
      iApply (ewp_wupd W3).
      iApply (ewp_vs with "H").
      iIntros (?) "HΦ !>".
      iMod "HP". iMod ("HΦ" with "HP"). done.
  Qed.

  (* ------------------------------------------------------------------------ *)
  (** Frame Rule. *)

  Lemma ewp_frame_r W1 W2 e Ψ Φ R :
    EWP e @ W1, W2 <| Ψ |> {{ v, Φ v }} -∗ R -∗ EWP e @ W1, W2 <| Ψ |> {{ v, Φ v ∗ R }}.
  Proof. by iIntros "He HR"; iApply (ewp_vs with "He"); iFrame; auto. Qed.

  Lemma ewp_frame_l W1 W2 e Ψ Φ R :
    R -∗ EWP e @ W1, W2 <| Ψ |> {{ v, Φ v }} -∗ EWP e @ W1, W2 <| Ψ |> {{ v, R ∗ Φ v }}.
  Proof. by iIntros "HR He"; iApply (ewp_vs with "He"); iFrame; auto. Qed.

  Lemma ewp_frame_step_l {W1} W2 W3 W4 e Ψ Φ R :
    TCEq (to_val e) None → TCEq (to_eff e) None →
    (|=⟨W1,W2⟩=> ▷ (|=⟨W3,W4⟩=> R)) ∗ EWP e @ W2,W3 <| Ψ |> {{ Φ }} ⊢
    EWP e @ W1,W4 <| Ψ |> {{ v, R ∗ Φ v }}.
  Proof.
    iIntros (??) "[Hu Hwp]". iApply (ewp_step_wupd with "Hu").
    iApply (ewp_vs with "Hwp"). by iIntros (?) "$!>$".
  Qed.
  Lemma ewp_frame_step_r {W1} W2 W3 W4 e Ψ Φ R :
    TCEq (to_val e) None → TCEq (to_eff e) None →
    EWP e @ W2,W3 <| Ψ |> {{ Φ }} ∗ (|=⟨W1,W2⟩=> ▷ (|=⟨W3,W4⟩=> R)) ⊢
    EWP e @ W1,W4 <| Ψ |> {{ v, Φ v ∗ R }}.
  Proof.
    iIntros (??) "[Hwp Hu]". iApply (ewp_step_wupd with "Hu").
    iApply (ewp_vs with "Hwp"). by iIntros (?) "$!>$".
  Qed.

  Lemma ewp_frame_step_l' W1 W2 e Ψ Φ R :
    TCEq (to_val e) None → TCEq (to_eff e) None → ▷ R ∗ EWP e @ W1,W2 <| Ψ |> {{ Φ }} ⊢ EWP e @ W1,W2 <| Ψ |> {{ v, R ∗ Φ v }}.
  Proof. iIntros (??) "[??]". iApply (ewp_frame_step_l W1 W2); try iFrame; eauto. Qed.
  Lemma ewp_frame_step_r' W1 W2 e Ψ Φ R :
    TCEq (to_val e) None → TCEq (to_eff e) None → EWP e @ W1,W2 <| Ψ |> {{ Φ }} ∗ ▷ R ⊢ EWP e @ W1,W2 <| Ψ |> {{ v, Φ v ∗ R }}.
  Proof. iIntros (??) "[??]". iApply (ewp_frame_step_r W1 W2); try iFrame; eauto. Qed.

  Lemma ewp_world_frame_r W1 W2 Wf e Ψ Φ :
    EWP e @ W1, W2 <| Ψ |> {{ Φ }} -∗ EWP e @ W1<+>Wf, W2<+>Wf <| Ψ |> {{ Φ }}.
  Proof.
    iIntros "He".
    iApply (wupd_ewp ⊥). iApply (ewp_wupd ⊥).
    iMod (wupd_ewp_inv ⊥ with "He") as "He"; [world_solver..|].
    iDestruct (ewp_wupd_inv ⊥ with "He") as "He"; first world_solver.
    iApply wupd_world_intro; first world_solver. iIntros "Hclose".
    iApply (ewp_vs with "He").
    iIntros (v) "H !>".
    iMod "H" as "$".
    iMod "Hclose". by rewrite left_id.
  Qed.

  Lemma ewp_world_frame_l W1 W2 Wf e Ψ Φ :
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

  Lemma ewp_pure_step_lc' W1 W2 e e' Ψ Φ :
    pure_prim_step e e' →
      ▷ (£ 1 -∗ EWP e' @ W1, W2 <| Ψ |> {{ Φ }}) -∗
          EWP e @ W1, W2 <| Ψ |> {{ Φ }}.
  Proof.
    intros Hstep.
      destruct (to_val e) as [ v         |] eqn:He;
    [|destruct (to_eff e) as [(v, k)|] eqn:He'].
    - by specialize (val_not_pure' _ _   e' He).
    - by specialize (eff_not_pure' _ _ e' He').
    - rewrite !(ewp_unfold W1 W2 e) /ewp_pre He He'.
      iIntros "Hewp" (σ₁ ns κ κs nt) "Hs".
      iMod (wupd_world_subseteq ⊥) as "Hclose"; [by world_solver|].
      iModIntro. iSplitR;
      [iPureIntro; by apply (pure_prim_step_imp_reducible _ e')|].
      iIntros (e₂ σ₂ Hstep') "Hcred".
      destruct (pure_prim_step_det _ _ Hstep _ _ Hstep') as (-> & ->).
      simpl. iIntros "!> !>".
      iMod (state_interp_mono with "Hs") as "Hs". iModIntro.
      induction num_laters_per_step as [|k IH]; simpl.
      + destruct σ₁,σ₂. iFrame. iApply wupd_ewp.
        iMod "Hclose".
        iApply "Hewp". by iFrame.
      + iIntros "!>!>!>".
        iDestruct "Hcred" as "[_ Hcred]".
        apply IH.
  Qed.

  Corollary ewp_pure_step_lc W1 W2 e e' Ψ Φ :
    pure_prim_step e e' →
      (£ 1 -∗ EWP e' @ W1, W2  <| Ψ |> {{ Φ }}) -∗
          EWP e @ W1, W2  <| Ψ |> {{ Φ }}.
  Proof.
    iIntros (Hstep) "Hewp".
    iApply ewp_pure_step_lc'; first exact Hstep.
    auto.
  Qed.

  Corollary ewp_pure_step' W1 W2 e e' Ψ Φ :
    pure_prim_step e e' →
      ▷ EWP e' @ W1, W2  <| Ψ |> {{ Φ }} -∗
          EWP e @ W1, W2  <| Ψ |> {{ Φ }}.
  Proof.
    iIntros (Hstep) "Hewp".
    iApply ewp_pure_step_lc'; first exact Hstep.
    auto.
  Qed.

  Corollary ewp_pure_step W1 W2 e e' Ψ Φ :
    pure_prim_step e e' →
      EWP e' @ W1, W2  <| Ψ |> {{ Φ }} -∗
        EWP e @ W1, W2  <| Ψ |> {{ Φ }}.
  Proof. iIntros "% Hwp". by iApply (ewp_pure_step' with "Hwp"). Qed.

  Corollary ewp_pures' W1 W2 e e' Ψ Φ :
    tc pure_prim_step e e' →
      ▷ EWP e' @ W1, W2  <| Ψ |> {{ Φ }} -∗
          EWP e @ W1, W2  <| Ψ |> {{ Φ }}.
  Proof.
    intros Hstep; iInduction Hstep as [|] "IH".
    - by iApply ewp_pure_step'.
    - iIntros "Hewp". rename select (pure_prim_step _ _) into Hs.
      iApply ewp_pure_step'. apply Hs. iNext. by iApply "IH".
  Qed.

  Corollary ewp_pures W1 W2 e e' Ψ Φ :
    rtc pure_prim_step e e' →
      EWP e' @ W1, W2  <| Ψ |> {{ Φ }} -∗
        EWP e @ W1, W2  <| Ψ |> {{ Φ }}.
  Proof.
    intros Hstep; iInduction Hstep as [|] "IH".
    - by iIntros "?".
    - iIntros "Hewp". rename select (pure_prim_step _ _) into Hs.
      iApply ewp_pure_step. apply Hs. by iApply "IH".
  Qed.

  (* Combination of [ewp_eff] and [ewp_pure_step]. *)
  Lemma ewp_do_wupd W1 W2 v Ψ Φ :
  (|=⟨W1,⊥⟩=> iEff_car Ψ v (λ r, |=⟨⊥,W2⟩=> Φ r)) -∗
    EWP do: v @ W1, W2  <| Ψ |> {{ Φ }}.
  Proof.
    iIntros "HΨ". iApply ewp_pure_step. { by apply pure_prim_step_Do. }
    iApply ewp_eff.
    iMod "HΨ". iModIntro.
    iApply (iEff_mono with "[] HΨ").
    iIntros (w) "HΦ !>!>".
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

  (* ------------------------------------------------------------------------ *)
  (** Bind Rule. *)

  Lemma ewp_eff_steps k `{NeutralEctx k} W1 W2 v k' Ψ Φ :
    EWP Eff v (k ++ k') @ W1, W2 <| Ψ |> {{ Φ }} -∗
      EWP fill k (Eff v k') @ W1, W2 <| Ψ |> {{ Φ }}.
  Proof. by apply ewp_pures, rtc_pure_prim_step_Eff. Qed.

  Lemma ewp_bind k `{NeutralEctx k} {W1} W2 W3 e e' Ψ Φ :
    e' = fill k e  →
      EWP e @ W1, W2 <| Ψ |> {{ v,
        EWP fill k (of_val v) @ W2, W3 <| Ψ |> {{ Φ }} }} ⊢
          EWP e' @ W1, W3 <| Ψ |> {{ Φ }}.
  Proof.
    intros ->. iLöb as "IH" forall (W1 W2 W3 e).
    rewrite !(ewp_unfold W1 W2 e) /ewp_pre.
      destruct (to_val e) as [ v          |] eqn:He;
    [|destruct (to_eff e) as [(v, [|ki' k'])|] eqn:He'].
    - rewrite <- (of_to_val _ _ He). iIntros "H".
      by iApply wupd_ewp.
    - iIntros "H".
      rewrite <- (of_to_eff _ _ _ He').
      iApply ewp_eff_steps.
      iApply ewp_eff.
      iApply (iEff_mono with "[] H").
      iIntros (w) "HQ". do 2 iModIntro.
      iMod "HQ". rewrite right_id_L. iApply "HQ".
    - iIntros "H".
      rewrite <- (of_to_eff _ _ _ He').
      iApply ewp_eff_steps.
      iApply ewp_eff.
      iApply (iEff_mono with "[] H").
      iIntros (w) ">HQ !>".
      destruct (k ++ ki' :: k') eqn:Heq.
      { apply app_eq_nil in Heq as [_ ?]. discriminate. }
      iNext.
      rewrite -Heq fill_app; iApply "IH"; by iApply "HQ".
    - rewrite !ewp_unfold /ewp_pre.
      rewrite (fill_not_val _ _ He) (fill_not_eff k _ He').
      iIntros "Hewp" (σ₁ ns k' ks nt) "Hs".
      iMod ("Hewp" $! σ₁ with "Hs") as "[% Hewp]". iModIntro.
      iSplitR; [iPureIntro; by apply reducible_fill|].
      iIntros (e₂ σ₂) "%Hstep Hcred".
      simpl in Hstep.
      destruct (Ectx_prim_step_inv k _ _ _ He He' Hstep) as [e' [Hstep' ->]].
      iMod ("Hewp" $! e' σ₂ Hstep' with "Hcred") as "Hewp". iIntros "!> !>".
      iMod "Hewp". iModIntro.
      iApply (step_wupdN_wand with "[Hewp]"); first by iApply "Hewp".
      iIntros "H". iDestruct "H" as "[$ Hewp]".
      by iApply "IH".
  Qed.

  Lemma ewp_bind' f `{NeutralFrame f} {W1} W2 W3 e e' Ψ Φ :
    e' = fill_frame f e  →
      EWP e  @ W1, W2 <| Ψ |> {{ v,
        EWP fill_frame f (of_val v) @ W2, W3 <| Ψ |> {{ Φ }} }} ⊢
          EWP e' @ W1, W3 <| Ψ |> {{ Φ }}.
  Proof. intros ->. by iApply (ewp_bind [f]). Qed.

  (* If [e] does not perform effects, then it is sound to "bind" [e]
     under an arbitrary evaluation context [k]. *)
  Lemma ewp_pure_bind k {W1} W2 W3 e e' Ψ Φ :
    e' = fill k e  →
      EWP e @ W1, W2 {{ v, EWP fill k (of_val v) @ W2, W3 <| Ψ |> {{ Φ }} }} -∗
        EWP e' @ W1, W3 <| Ψ |> {{ Φ }}.
  Proof.
    intros ->. iLöb as "IH" forall (W1 W2 W3 e).
    rewrite !(ewp_unfold W1 W2 e) /ewp_pre.
      destruct (to_val e) as [ v          |] eqn:He;
    [|destruct (to_eff e) as [(v, k')|] eqn:He'].
    - rewrite <- (of_to_val _ _ He).
      iIntros "H". by iApply wupd_ewp.
    - destruct k'; by iIntros ">HFalse".
    - rewrite !ewp_unfold /ewp_pre.
      rewrite (fill_not_val _ _ He) (fill_not_eff k _ He').
      iIntros "Hewp"  (σ₁ ns k' ks nt) "Hs".
      iMod ("Hewp" $! σ₁ with "Hs") as "[% Hewp]". iModIntro.
      iSplitR; [iPureIntro; by apply reducible_fill|].
      iIntros (e₂ σ₂) "%Hstep Hcred".
      destruct (Ectx_prim_step_inv k _ _ _ He He' Hstep) as [e' [Hstep' ->]].
      iMod ("Hewp" $! e' σ₂ Hstep' with "Hcred") as "Hewp". iIntros "!> !>".
      iMod "Hewp". iModIntro.
      iApply (step_wupdN_wand with "[Hewp]"); first by iApply "Hewp".
      iIntros "H". iDestruct "H" as "[$ Hewp]".
      by iApply "IH".
  Qed.

  Lemma ewp_world_alloc_l W1 W2 W3 e Ψ Φ :
    iWorld_car W1 -∗
    EWP e @ W1 <+> W2, W1 <+> W3 <| Ψ |> {{ v, |=⟨W1<+>W3, W3⟩=> Φ v }} -∗
    EWP e @ W2, W3 <| Ψ |> {{ Φ }}.
  Proof.
    iIntros "HW1 He".
    iMod (wupd_world_alloc_l with "HW1") as "_".
    iApply ewp_wupd.
    iApply (ewp_vs with "He").
    by iIntros (?) "H !>".
  Qed.

  Lemma ewp_world_alloc_l_pre W1 W2 W3 e Ψ Φ :
    iWorld_car W1 -∗
    EWP e @ W1 <+> W2, W3 <| Ψ |> {{ v, Φ v }} -∗
    EWP e @ W2, W3 <| Ψ |> {{ Φ }}.
  Proof.
    iIntros "HW1 He".
    iMod (wupd_world_alloc_l with "HW1") as "_".
    iApply (ewp_vs with "He").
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
    iApply (ewp_vs with "He").
    by iIntros (?) "H !>".
  Qed.

  Lemma ewp_world_alloc_r_pre W1 W2 W3 e Ψ Φ :
    iWorld_car W1 -∗
    EWP e @ W2 <+> W1, W3 <| Ψ |> {{ v, Φ v }} -∗
    EWP e @ W2, W3 <| Ψ |> {{ Φ }}.
  Proof.
    iIntros "HW1 He".
    iMod (wupd_world_alloc_r  with "HW1") as "_".
    iApply (ewp_vs with "He").
    by iIntros (?) "H !>".
  Qed.

  (* ------------------------------------------------------------------------ *)
  (** Compatibility Lemmas. *)

  Lemma ewp_mono W1 W2 e Ψ Φ Φ' :
    (∀ v, Φ v ⊢ Φ' v) →
    EWP e @ W1, W2 <| Ψ |> {{ Φ }} ⊢
        EWP e @ W1, W2 <| Ψ |> {{ Φ' }}.
  Proof.
    iIntros (Hle) "He".
    iApply (ewp_vs with "He").
    iIntros (v) "HΦ !>". by iApply Hle.
  Qed.

  Lemma ewp_wand W1 W2 e Ψ Φ Φ' :
    EWP e @ W1, W2 <| Ψ |> {{ Φ }} -∗
      (∀ v, Φ v -∗ Φ' v) -∗
        EWP e @ W1, W2 <| Ψ |> {{ Φ' }}.
  Proof.
    iIntros "He HΦ".
    iApply (ewp_vs with "He").
    iIntros (v) "HΦv !>". by iApply "HΦ".
  Qed.
  Lemma ewp_wand_l W1 W2 e Ψ Φ R :
    R ∗ EWP e @ W1,W2 <| Ψ |> {{ Φ }} ⊢ EWP e @ W1,W2 <| Ψ |> {{ v, R ∗ Φ v }}.
  Proof. iIntros "[? H]". iApply (ewp_wand with "H"). auto with iFrame. Qed.
  Lemma ewp_wand_r W1 W2 e Ψ Φ R :
    EWP e @ W1,W2 <| Ψ |> {{ Φ }} ∗ R ⊢ EWP e @ W1,W2 <| Ψ |> {{ v, Φ v ∗ R }}.
  Proof. iIntros "[H ?]". iApply (ewp_wand with "H"). auto with iFrame. Qed.
  Lemma ewp_frame_wand W1 W2 e Ψ Φ R :
    R -∗ EWP e @ W1,W2 <| Ψ |> {{ v, R -∗ Φ v }} -∗ EWP e @ W1,W2 <| Ψ |> {{ Φ }}.
  Proof.
    iIntros "HR HWP". iApply (ewp_wand with "HWP").
    iIntros (v) "HΦ". by iApply "HΦ".
  Qed.

  Lemma ewp_step W1 W2 e Ψ Φ :
    (∃ e', prim_step e [] e') →
    (∀ κ e', prim_step e κ e' → κ = []) →
    ▷(∀ e', ⌜prim_step e [] e'⌝ -∗ EWP e' @ W1, W2  <| Ψ |> {{ Φ }}) -∗
        EWP e @ W1, W2  <| Ψ |> {{ Φ }}.
  Proof.
    intros [e'0 Hstep] Hno_obs.
    - rewrite !(ewp_unfold W1 W2 e) /ewp_pre.
      rewrite (val_prim_stuck _ _ _ Hstep).
      rewrite (eff_prim_stuck _ _ _ Hstep).
      iIntros "Hewp" (σ₁ ns κ κs nt) "Hs".
      iMod (wupd_world_subseteq ⊥) as "Hclose"; [by world_solver|].
      iModIntro.
      iSplit. { iPureIntro. by exists [],e'0,(),[]. }
      iIntros (e₂ σ₂ Hstep') "_".
      simpl. iIntros "!> !>".
      iMod (state_interp_mono with "Hs") as "Hs". iModIntro.
      induction num_laters_per_step as [|k IH]; simpl.
      + destruct σ₁,σ₂.
        simpl in Hstep'.
        pose proof (Hno_obs _ _ Hstep') as ->.
        iFrame. iApply wupd_ewp.
        iMod "Hclose".
        iApply "Hewp". by iFrame.
      + iIntros "!>!>!>".
        apply IH.
  Qed.

End reasoning_rules.
