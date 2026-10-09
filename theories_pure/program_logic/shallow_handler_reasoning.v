(* shallow_handler_reasoning.v *)
(* This file is originally part of Hazel
   (program_logic/shallow_handler_reasoning.v), and it has been modified for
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

(* This file introduces reasoning rules for shallow effect handlers. *)

From iris.proofmode Require Import proofmode.
From pureficus.program_logic Require Import protocols wupd
                                        weakest_precondition
                                        ectx_rules
                                        basic_reasoning_rules
                                        state_reasoning.


(* ========================================================================== *)
(** * Shallow-Handler Judgment. *)

(* A shallow-handler judgment provides the specification of both return and
   effect branches of a (shallow) handler. *)

(* -------------------------------------------------------------------------- *)
(** Definition. *)

Definition shallow_handler `{!heapGS Σ}
  (Ψ : iEffO (Σ:=Σ))
  (Φ : val -d> iPropO Σ)
  (h r : expr)
  (Ψ' : iEffO (Σ:=Σ))
  (Φ' : val -d> iPropO Σ) : iProp Σ :=

  (* Correctness of the return branch. *)
  (∀ (y : val), Φ y -∗ EWP r y <| Ψ' |> {{ Φ' }}) ∧

  (* Correctness of the effect branch -- one-shot case. *)
  (∀ (v k : val),
    iEff_car Ψ v (λ w, EWP k w <| Ψ |> {{ Φ }}) -∗
      EWP h v k <| Ψ' |> {{ Φ' }}).


(* -------------------------------------------------------------------------- *)
(** Non-expansiveness. *)

Global Instance shallow_handler_ne `{!heapGS Σ} n :
  Proper
    ((dist n) ==> (dist n) ==> (dist n) ==>
    (dist n) ==> (dist n) ==> (dist n) ==> (dist n))
  (shallow_handler (Σ:=Σ)).
Proof.
  intros ??? ??? ??-> ??-> ??? ???. rewrite /shallow_handler.
  repeat (apply iEff_car_ne || apply iWorld_car_ne || solve_proper || f_equiv).
Qed.
Global Instance shallow_handler_proper `{!heapGS Σ} :
  Proper ((≡) ==> (≡) ==> (≡) ==> (≡) ==> (≡) ==> (≡) ==> (≡))
  (shallow_handler (Σ:=Σ)).
Proof.
  intros ??? ??? ??? ??? ??? ???.
  apply equiv_dist=>n. by apply shallow_handler_ne; apply equiv_dist.
Qed.


(* -------------------------------------------------------------------------- *)
(** Monotonicity. *)

(* The shallow-handler judgment is contravariant
   on the handlee protocol, Ψ. *)
Lemma shallow_handler_mono `{!heapGS Σ}
  Ψ Ψ'' Φ h r Ψ' Φ' :
  shallow_handler Ψ Φ h r Ψ' Φ' -∗
    (Ψ'' ⊑ Ψ)%ieff -∗
      shallow_handler Ψ'' Φ h r Ψ' Φ'.
Proof.
  iIntros "Hhandler #HΨ". iSplit.
  - iIntros (y) "Hy". by iApply "Hhandler".
  - iIntros (v k) "HΨ''". iDestruct "Hhandler" as "[_ Hh]".
    iApply ("Hh").
    iApply "HΨ".
    iApply (iEff_mono with "[] HΨ''").
    iIntros (w) "Hkw".
    iApply (ewp_pers_wmono with "Hkw"); auto.
Qed.

(* The shallow-handler judgment is covariant
   on the handler protocol, Ψ'. *)
Lemma shallow_handler_mono' `{!heapGS Σ}
  Ψ Ψ'' Φ h r Ψ' Φ' :
  shallow_handler Ψ Φ h r Ψ' Φ' -∗
    (Ψ' ⊑ Ψ'')%ieff -∗
      shallow_handler Ψ Φ h r Ψ'' Φ'.
Proof.
  iIntros "Hhandler #HΨ'". iSplit.
  - iIntros (y) "Hy". iDestruct "Hhandler" as "[Hr _]".
    iSpecialize ("Hr" with "Hy").
    by iApply (ewp_pers_wmono with "Hr"); auto.
  - iIntros (v k) "HΨ1". iDestruct "Hhandler" as "[_ Hh]".
    iSpecialize ("Hh" with "HΨ1").
    by iApply (ewp_pers_wmono with "Hh"); auto.
Qed.


(* ========================================================================== *)
(** * Reasoning Rules. *)

(* -------------------------------------------------------------------------- *)
(** Invoking a One-Shot Continuation. *)

(* We prove this reasoning rule as an auxiliary principle in the proof
   of soundness of the reasoning rule for shallow handlers. *)

Lemma ewp_ectx_cont_lc `{!heapGS Σ} K W1 W2 Ψ Φ k (w : val) :
  ▷ (£ 1 -∗ EWP[K] fill k w @ W1, W2 <| Ψ |> {{ Φ }}) -∗
      EWP[K] (ContV k) w @ W1, W2 <| Ψ |> {{ Φ }}.
Proof.
  iIntros "Hk".
  rewrite !(ewp_ectx_unfold _ _ _ (App _ _)) /ewp_ectx_pre //=.
  iIntros (n ms Len) "(HTR & Hms & Hκ)".
  (* iDestruct (simpl_heap_valid with "Hσ Hl") as %simpl_heap_valid. *)
  (* iMod (simpl_heap_update _ _ _ true with "Hσ Hl") as "[Hσ Hl]". *)
  iMod (wupd_world_subseteq ⊥) as "Hclose"; first world_solver.
  iModIntro. iRight. iSplit.
  - iPureIntro. rewrite /reducible //=.
    exists [], (fill k w), (), []. simpl.
    apply (Ectx_prim_step _ _ [] (ContV k w) (fill k w)); try done.
    apply ContS; by eauto.
  - iIntros (e₂ Hstep).
    simpl in Hstep.
    specialize (prim_step_inv_Cont _ _ _ Hstep) as ->.
    (* rewrite app_nil_l. *)
    iIntros "Hcred".
    iDestruct (snapshot_latest_step with "Hκ") as "$".
    { by apply restricted_prim_step_fill. }
    iMod (TR_incr with "HTR") as "[$ _]".
    repeat iModIntro. iMod "Hclose".
    by iApply "Hk".
Qed.

Lemma ewp_cont_lc `{!heapGS Σ} W1 W2 Ψ Φ k (w : val) :
  ▷ (£ 1 -∗ EWP fill k w @ W1, W2 <| Ψ |> {{ Φ }}) -∗
      EWP (ContV k) w @ W1, W2 <| Ψ |> {{ Φ }}.
Proof.
  rewrite ewp_unfold.
  iIntros "Hk" (K).
  iApply ewp_ectx_cont_lc.
  iIntros "!> Hcred".
  iApply ("Hk" with "Hcred").
Qed.

Lemma ewp_ectx_cont `{!heapGS Σ} K W1 W2 Ψ Φ k (w : val) :
  ▷ EWP[K] fill k w @ W1, W2 <| Ψ |> {{ Φ }} -∗
      EWP[K] (ContV k) w @ W1, W2 <| Ψ |> {{ Φ }}.
Proof.
  iIntros "Hk".
  iApply (ewp_ectx_cont_lc with "[Hk]").
  auto with iFrame.
Qed.

Lemma ewp_cont `{!heapGS Σ} W1 W2 Ψ Φ k (w : val) :
  ▷ EWP fill k w @ W1, W2 <| Ψ |> {{ Φ }} -∗
      EWP (ContV k) w @ W1, W2 <| Ψ |> {{ Φ }}.
Proof.
  iIntros "Hk".
  iApply (ewp_cont_lc with "[Hk]").
  auto with iFrame.
Qed.


(* -------------------------------------------------------------------------- *)
(** Reasoning about Shallow Handlers. *)

Lemma ewp_ectx_try_with `{!heapGS Σ} K Ψ Φ Ψ' Φ' e h r :
  EWP[K++[TryWithCtx h r]] e <| Ψ |> {{ Φ }} -∗
    shallow_handler Ψ Φ h r Ψ' Φ' -∗
      EWP[K] (TryWith e h r) <| Ψ' |> {{ Φ' }}.
Proof.
  iLöb as "IH" forall (e).
  destruct (to_val e) as [ v         |] eqn:He; [|
  destruct (to_eff e) as [(v, k)|] eqn:He' ].
  (* Return branch. *)
  - rewrite <-(of_to_val _ _ He).
    iIntros "HΦ [Hr _]".
    iDestruct (ewp_ectx_value_inv with "HΦ") as "HΦ".
    iApply ewp_ectx_pure_step'. { apply restricted_prim_step_TryWithVal. }
    iNext. iMod "HΦ".
    rewrite ewp_unfold.
    by iApply ("Hr" with "HΦ").
  (* Effect branch. *)
  - rewrite <-(of_to_eff _ _ _  He').
    iIntros "Heff [_ Hh]".
    rewrite -ewp_ectx_eff_eq.
    iApply ewp_ectx_pure_step. { apply restricted_prim_step_TryWithEff. }
    iMod "Heff".
    rewrite ewp_unfold.
    iApply ("Hh" with "[Heff]").
    iApply (iEff_mono with "[] Heff").
    iIntros (w) ">Hk".
    iIntros (K').
    iApply ewp_ectx_pure_step'. { apply restricted_prim_step_Cont. }
    iNext. iRevert (K'). done.
  (* One execution step. *)
  - iIntros "He Hhandler".
    rewrite !(ewp_ectx_unfold _ _ _ (TryWith _ _ _))
            !(ewp_ectx_unfold _ _ _ e) /ewp_ectx_pre He He' //=.
    iIntros (n ms Len) "(HTR & Hms & Hss)".
    change (TryWith e h r) with (fill [TryWithCtx h r] e).
    rewrite -fill_app.
    iSpecialize ("He" $! n ms Len with "[$]").
    iMod "He" as "[?|He]"; iModIntro; [by iLeft|iRight].
    iDestruct "He" as "[%H He]".
    iSplit.
    + iPureIntro. revert H; unfold reducible. simpl.
      rewrite /prim_step'; simpl.
      destruct 1 as [obs [e₄ [σ₄ [efs Hstep]]]].
      case efs in Hstep; [|done].
      inversion Hstep as [k e1' e2' Heq1 Heq2 Hhead]. simplify_eq.
      exists obs, (TryWith (fill k e2') h r), σ₄, [].
      by apply (Ectx_prim_step _ _ ((TryWithCtx h r) :: k) e1' e2').
    + iIntros (e₄) "%Hstep Hcred".
      simpl in Hstep.
      assert (Hstep' : ∃ e₅, prim_step e e₅ ∧ e₄ = TryWith e₅ h r).
      { inversion Hstep as [k e1' e2' Heq1 Heq2 Hhead]. destruct k as [|f k].
        - simpl in H; simplify_eq. inversion Hhead; naive_solver.
        - destruct f; try naive_solver. simpl in *; simplify_eq.
          exists (fill k e2'). simpl. split;[| done].
          by apply (Ectx_prim_step _ _ k e1' e2').
      }
      destruct Hstep' as [e₅ [Hstep' ->]].
      iSpecialize ("He" $! e₅ Hstep' with "Hcred").
      iMod "He".
      iIntros "!> !>".
      iMod "He".
      iModIntro.
      rewrite fill_app. simpl fill.
      iDestruct "He" as "($ & $ & He)".
      iApply ("IH" with "He Hhandler").
Qed.

Lemma ewp_try_with `{!heapGS Σ} Ψ Φ Ψ' Φ' e h r :
  EWP e <| Ψ |> {{ Φ }} -∗
    shallow_handler Ψ Φ h r Ψ' Φ' -∗
      EWP (TryWith e h r) <| Ψ' |> {{ Φ' }}.
Proof.
  rewrite ewp_unfold.
  iIntros "Hewp Hhandler" (K).
  by iApply (ewp_ectx_try_with with "[Hewp]").
Qed.
