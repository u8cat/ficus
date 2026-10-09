(* This file is originally part of Iris (heap_lang/lib/array.v), and it has
   been modified for Ficus.

   Copyright: Iris developers and contributors
   Copyright (C) 2026 Zichen Zhang, Simon Oddershede Gregersen,
   and Joseph Tassarotti
   SPDX-License-Identifier: BSD-3-Clause OR LGPL-3.0-or-later *)

From iris.proofmode Require Import proofmode.
From ficus.program_logic Require Import reasoning_rules.
From ficus.language.effects Require Export heap_array.


(** Provides some array utilities:

* [array_free], to deallocate an entire array in one go.
* [array_copy_to], a function which copies to an array in-place.
* Using [array_copy_to] we also implement [array_clone], which allocates a fresh
array and copies to it.
* [array_init], to create and initialize an array with a given
function. Specifically, [array_init n f] creates a new array of size
[n] in which the [i]th element is initialized with [f #i]

*)

Definition array_free : val :=
  rec: "freeN" "ptr" "n" :=
    if: "n" ≤ #0 then #()
    else Free "ptr";;
         "freeN" ("ptr" + #1) ("n" - #1).

Definition array_copy_to : val :=
  rec: "array_copy_to" "dst" "src" "n" :=
    if: "n" ≤ #0 then #()
    else "dst" <- !"src";;
         "array_copy_to" ("dst" + #1) ("src" + #1) ("n" - #1).

Definition array_clone : val :=
  λ: "src" "n",
    let: "dst" := AllocN "n" #() in
    array_copy_to "dst" "src" "n";;
    "dst".

(* [array_init_loop src i n f] initializes elements
   [i], [i+1], ..., [n] of the array [src] to
   [f #i], [f #(i+1)], ..., [f #n] *)
Local Definition array_init_loop : val :=
  rec: "loop" "src" "i" "n" "f" :=
    if: "i" = "n" then #()
    else "src" + "i" <- "f" "i";;
         "loop" "src" ("i" + #1) "n" "f".

Definition array_init : val :=
  λ: "n" "f",
    let: "src" := AllocN "n" #() in
    array_init_loop "src" #0 "n" "f";;
    "src".

Section proof.
  Context `{!heapGS Σ, !heapES Σ}.

  Lemma ewp_array_free l vs (n : Z) W :
    n = length vs →
    {{{ l ↦∗ vs }}} array_free #l #n @ W <| FREE |> {{{ RET #(); True }}}.
  Proof.
    iIntros (Hlen Ψ Φ ?%activate) "Hl HΦ".
    iInduction vs as [|v vs IH] forall (l n Hlen); subst n; simpl; ewp_rec; ewp_pures.
    { iApply "HΦ". done. }
    iDestruct (array_cons with "Hl") as "[Hv Hl]".
    ewp_free. ewp_pures. iApply ("IH" with "[] Hl"); eauto with lia.
  Qed.

  Lemma ewp_array_copy_to (dst src : Z) vdst vsrc dq (n : Z) W :
    Z.of_nat (length vdst) = n → Z.of_nat (length vsrc) = n →
    {{{ dst ↦∗ vdst ∗ src ↦∗{dq} vsrc }}}
      array_copy_to #dst #src #n @ W <| LOAD<+>STORE |>
    {{{ RET #(); dst ↦∗ vsrc ∗ src ↦∗{dq} vsrc }}}.
  Proof.
    iIntros (Hvdst Hvsrc Ψ Φ ?%activate) "[Hdst Hsrc] HΦ".
    iInduction vdst as [|v1 vdst IH] forall (n dst src vsrc Hvdst Hvsrc);
      destruct vsrc as [|v2 vsrc]; simplify_eq/=; try lia; ewp_rec; ewp_pures.
    { iApply "HΦ". iModIntro. auto with iFrame. }
    iDestruct (array_cons with "Hdst") as "[Hv1 Hdst]".
    iDestruct (array_cons with "Hsrc") as "[Hv2 Hsrc]".
    ewp_load; ewp_store.
    ewp_smart_apply ("IH" with "[%] [%] Hdst Hsrc") as "[Hvdst Hvsrc]"; [ lia .. | ].
    iApply "HΦ"; by iFrame.
  Qed.

  Lemma ewp_array_clone l dq vl n W :
    Z.of_nat (length vl) = n →
    (0 < n)%Z →
    {{{ l ↦∗{dq} vl }}}
      array_clone #l #n @ W <| ARRAY_HEAP |>
    {{{ l', RET #l'; l' ↦∗ vl ∗ l ↦∗{dq} vl }}}.
  Proof.
    iIntros (Hvl Hn Ψ Φ ?%activate) "Hvl HΦ".
    ewp_lam.
    ewp_allocN dst as "Hdst".
    ewp_smart_apply (ewp_array_copy_to with "[$Hdst $Hvl]") as "[Hdst Hl]".
    - rewrite length_replicate Z2Nat.id; lia.
    - auto.
    - ewp_pures.
      iApply "HΦ"; by iFrame.
  Qed.

  Section array_init.
    Context (Q : nat → val → iProp Σ).
    Implicit Types (f v : val) (i j : nat).

    Local Lemma ewp_array_init_loop l i n k f W Ψ Φ `{!TCEffLe ARRAY_HEAP Ψ} :
      n = Z.of_nat (i + k) →
      ( (l + i) ↦∗ replicate k #() ∗
        [∗ list] j ∈ seq i k, EWP f #(j : nat) @ W <| Ψ |> {{ Q j }}) -∗
      ▷ (∀ vs, (⌜ length vs = k ⌝ ∗ (l + i) ↦∗ vs ∗ [∗ list] j↦v ∈ vs, Q (i + j) v) -∗ Φ #()) -∗
      EWP array_init_loop #l #i #n f @ W <| Ψ |> {{ Φ }}.
    Proof.
      protocol_parameter Ψ.
      iIntros (Hn) "[Hl Hf] HΦ".
      iInduction k as [|k IH] forall (i Hn); simplify_eq/=; ewp_rec; ewp_pures.
      { rewrite bool_decide_eq_true_2; last (repeat f_equal; lia).
        ewp_pures. iApply ("HΦ" $! []). iModIntro. auto. }
      rewrite bool_decide_eq_false_2; last naive_solver lia.
      iDestruct (array_cons with "Hl") as "[Hl HSl]".
      iDestruct "Hf" as "[Hf HSf]".
      ewp_smart_apply (ewp_wand with "Hf") as (v) "Hv". ewp_store. ewp_pures.
      rewrite (Z.add_1_r (Z.of_nat i)) -Nat2Z.inj_succ.
      iApply ("IH" with "[%] [HSl] HSf"); first lia.
      { by rewrite -Z.add_assoc Z.add_1_r -Nat2Z.inj_succ. }
      iIntros "!>" (vs). iDestruct 1 as (<-) "[HSl Hvs]".
      iApply ("HΦ" $! (v :: vs)). iSplit; [naive_solver|]. iSplitL "Hl HSl".
      - iFrame "Hl". by rewrite -Z.add_assoc Z.add_1_r -Nat2Z.inj_succ.
      - iEval (rewrite /= Nat.add_0_r; setoid_rewrite Nat.add_succ_r). iFrame.
    Qed.

    Lemma ewp_array_init n f W Ψ Φ `{!TCEffLe ARRAY_HEAP Ψ} :
      (0 < n)%Z →
      ([∗ list] i ∈ seq 0 (Z.to_nat n), EWP f #(i : nat) @ W <| Ψ |> {{ Q i }}) -∗
      ▷ (∀ l vs, (⌜Z.of_nat (length vs) = n⌝ ∗ l ↦∗ vs ∗ [∗ list] k↦v ∈ vs, Q k v) -∗ Φ #l) -∗
      EWP array_init #n f @ W <| Ψ |> {{ Φ }}.
    Proof.
      protocol_parameter Ψ.
      iIntros (Hn) "Hf HΦ". ewp_lam. ewp_allocN l as "Hl".
      ewp_smart_apply (ewp_array_init_loop _ 0 n (Z.to_nat n)
        with "[Hl $Hf] [HΦ]") as "!> %vs".
      { by rewrite /= Z2Nat.id; last lia. }
      { by rewrite right_id_L. }
      iDestruct 1 as (Hlen) "[Hl Hvs]". ewp_pures.
      iApply ("HΦ" $! _ vs). iModIntro. iSplit.
      { iPureIntro. by rewrite Hlen Z2Nat.id; last lia. }
      rewrite right_id_L. iFrame.
    Qed.
  End array_init.

  Section array_init_fmap.
    Context {A} (g : A → val) (Q : nat → A → iProp Σ).
    Implicit Types (xs : list A) (f : val).

    Local Lemma big_sepL_exists_eq vs :
      ([∗ list] k↦v ∈ vs, ∃ x, ⌜v = g x⌝ ∗ Q k x) -∗
      ∃ xs, ⌜ vs = g <$> xs ⌝ ∗ [∗ list] k↦x ∈ xs, Q k x.
    Proof.
      iIntros "Hvs". iInduction vs as [|v vs IH] forall (Q); simpl.
      { iExists []. by auto. }
      iDestruct "Hvs" as "[(%x & -> & Hv) Hvs]".
      iDestruct ("IH" with "Hvs") as (xs ->) "Hxs".
      iExists (x :: xs). by iFrame.
    Qed.

    Lemma ewp_array_init_fmap n f W Ψ Φ `{!TCEffLe ARRAY_HEAP Ψ} :
      (0 < n)%Z →
      ( [∗ list] i ∈ seq 0 (Z.to_nat n),
          EWP f #(i : nat) @ W <| Ψ |> {{ v, ∃ x, ⌜v = g x⌝ ∗ Q i x }} ) -∗
      ▷(∀ l xs, (⌜Z.of_nat (length xs) = n⌝ ∗ l ↦∗ (g <$> xs) ∗ [∗ list] k↦x ∈ xs, Q k x) -∗ Φ #l) -∗
      EWP array_init #n f @ W <| Ψ |> {{ Φ }}.
    Proof.
      protocol_parameter Ψ.
      iIntros (Hn) "Hf HΦ". iApply (ewp_array_init with "Hf"); first done.
      iIntros "!>" (l vs). iDestruct 1 as (<-) "[Hl Hvs]".
      iDestruct (big_sepL_exists_eq with "Hvs") as (xs ->) "Hxs".
      iApply "HΦ". iFrame "Hl Hxs". by rewrite length_fmap.
    Qed.
  End array_init_fmap.
End proof.
