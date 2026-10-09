(* deep_handler_reasoning.v *)
(* This file is originally part of Hazel
   (program_logic/deep_handler_reasoning.v), and it has been modified for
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

(* This file introduces reasoning rules for deep handlers. *)

From iris.proofmode Require Import proofmode.
From pureficus.program_logic Require Import protocols weakest_precondition
                                        basic_reasoning_rules state_reasoning
                                        shallow_handler_reasoning tactics.

(* ========================================================================== *)
(** * Implementation. *)

(* We introduce deep handlers as a derived construct of [peff_lang]. A deep
   handler is expressed as a recursive shallow handler that wraps itself
   over the captured continuation. *)

Definition deep_try_with : val :=
  rec: "deep" "tk" "h" "r" :=
    TryWith ("tk" #())
      (* Effect: *) (λ: "v" "k",
        "h" "v" (λ: "w", "deep" (λ: <>, "k" "w") "h" "r"))
      (* Return: *) "r".
Arguments deep_try_with : simpl never.

Definition DeepTryWith' (e : expr) (h r : val) : expr := (

  let: "tk" := λ: <>, e in (* Introduce [tk] before [deep], because [e] is
                               an expression, so [e] might have free
                               occurrences of [deep]. *)
  deep_try_with "tk" h r

)%E.

Notation DeepTryWith e h r :=
  (App (App (App deep_try_with (Lam BAnon e)) h) r) (only parsing).

Notation DeepTryWithV e h r :=
  (App (App (App deep_try_with (LamV BAnon e)) h) r) (only parsing).

Notation "'deep-try:' e 'with' 'effect' h | 'return' r 'end'" :=
  (DeepTryWith e h r)
  (e, h, r at level 200, only parsing) : expr_scope.


(* ========================================================================== *)
(** * Deep-Handler Judgment. *)

(* To specify deep handlers, and thereby state their reasoning principles,
   we introduce the _deep-handler judgment_, an assertion comprising the
   specification of both return and effect branches. The deep-handler
   judgment is a recursive definition, which fact reflects the recursive
   behavior of deep handlers: to reason about the resumption of the
   continuation, one must reason about the new handler instance that
   is consequently installed. *)

Section deep_handler_judgment.
  Context `{!heapGS Σ}.

  (* ------------------------------------------------------------------------ *)
  (** Definition. *)

  Notation deep_handler_type :=
    (iEffO (Σ:=Σ) -d> (val -d> iPropO Σ) -d>
      expr -d> expr -d>
        iEffO (Σ:=Σ) -d> (val -d> iPropO Σ) -d> iPropO Σ)
    (only parsing).

  Definition deep_handler_pre : deep_handler_type → deep_handler_type :=
    (λ deep_handler Ψ Φ h r Ψ' Φ',

      (* Correctness of the return branch. *)
      (∀ (y : val), Φ y -∗ EWP r y <| Ψ' |>  {{ Φ' }}) ∧

      (* Correctness of the effect branch -- one-shot case. *)
      (∀ (v k : val),
         (iEff_car Ψ v (λ w, ∀ Ψ'' Φ'',
           ▷ deep_handler Ψ Φ h r Ψ'' Φ'' -∗
             EWP k w <| Ψ'' |> {{ Φ'' }})) -∗
           EWP h v k <| Ψ' |> {{ Φ' }})

    )%I.

  Local Instance deep_handler_pre_contractive : Contractive deep_handler_pre.
  Proof.
    rewrite /deep_handler_pre => n deep deep' Hne Ψ Φ h r Ψ' Φ'.
    repeat (f_contractive || f_equiv). intros ?; simpl.
    repeat (f_contractive || f_equiv). apply Hne.
  Qed.
  Definition deep_handler_def := fixpoint deep_handler_pre.
  Definition deep_handler_aux : seal deep_handler_def. Proof. by eexists. Qed.
  Definition deep_handler := deep_handler_aux.(unseal).
  Definition deep_handler_eq : deep_handler = deep_handler_def
    := deep_handler_aux.(seal_eq).
  Arguments deep_handler _%_ieff _%_I _%_V _%_V _%_ieff _%_I.

  Global Lemma deep_handler_unfold Ψ Φ h r Ψ' Φ' :
    deep_handler Ψ Φ h r Ψ' Φ' ⊣⊢
      deep_handler_pre deep_handler Ψ Φ h r Ψ' Φ'.
  Proof.
    rewrite deep_handler_eq /deep_handler_def.
    by apply (fixpoint_unfold deep_handler_pre).
  Qed.


  (* ------------------------------------------------------------------------ *)
  (** Non-expansiveness. *)

  Global Instance deep_handler_ne n:
    Proper
      ((dist n) ==>  (dist n) ==> (dist n) ==>
         (dist n) ==> (dist n) ==> (dist n) ==> (dist n))
    deep_handler.
  Proof.
    induction (lt_wf n) as [n _ IH]=>
      Ψ1 Ψ2 HΨ Φ1 Φ2 HΦ ??-> ??->
      Ψ1' Ψ2' HΨ' Φ1' Φ2' HΦ'.
    rewrite !deep_handler_unfold /deep_handler_pre.
    repeat (apply iEff_car_ne||apply iWorld_car_ne||apply ewp_ne||f_contractive||f_equiv);
    try done; try (eapply dist_le; eauto with lia).
    - intros ?.
      do 2 (f_equiv=>?).
      f_equiv; f_contractive_fin;
      apply IH; try lia; eapply dist_le; eauto with lia.
  Qed.
  Global Instance deep_handler_proper :
    Proper ((≡) ==> (≡) ==> (≡) ==>
              (≡) ==> (≡) ==> (≡) ==> (≡)) deep_handler.
  Proof. repeat intros ?. apply equiv_dist=>n.
         by apply deep_handler_ne; apply equiv_dist.
  Qed.

End deep_handler_judgment.


(* ========================================================================== *)
(** * Reasoning Rule for Deep Handlers. *)

Lemma ewp_deep_try_with `{!heapGS Σ} Ψ Φ
  (h r : val) Ψ' Φ' e :
  EWP e <| Ψ |> {{ Φ }} -∗
    deep_handler Ψ Φ h r Ψ' Φ' -∗
      EWP DeepTryWithV e h r <| Ψ' |> {{ Φ' }}.
Proof.
  iIntros "He Hhandler".
  iLöb as "IH" forall (Φ Φ' Ψ' e).
  ewp_lam. ewp_pures.
  rewrite deep_handler_unfold.
  ewp_pures.
  iApply (ewp_try_with Ψ with "[He] [Hhandler]"); [|iSplit].
  - ewp_pures. by iApply "He".
  - iIntros (y) "Hy". ewp_pures.
    iDestruct "Hhandler" as "[Hr _]".
    iApply ("Hr" with "Hy").
  - iIntros (v k) "Hk". ewp_pures.
    iDestruct "Hhandler" as "(_&Hh)". iApply "Hh".
    iApply (iEff_mono with "[] Hk").
    iIntros (w) "Hk".
    iIntros (W'' Φ'') "Hdeep".
    ewp_pures. iApply ("IH" with "[Hk] Hdeep").
    by ewp_pures.
Qed.
