(* This file is originally part of Iris (heap_lang/lib/clairvoyant_coin.v),
   and it has been modified for Ficus.

   Copyright: Iris developers and contributors
   Copyright (C) 2025-2026 Zichen Zhang, Simon Oddershede Gregersen,
   and Joseph Tassarotti
   SPDX-License-Identifier: BSD-3-Clause OR LGPL-3.0-or-later *)

From iris.proofmode Require Import proofmode.
From iris.algebra Require Import excl.
From ficus.program_logic Require Import reasoning_rules.
From ficus.language Require Export pick.
From ficus.language.effects Require Export heap proph.

(** The clairvoyant coin predicts all the values that it will
*non-deterministically* choose throughout the execution of the
program. This can be seen in the spec. The predicate [coin c bs]
expresses that [bs] is the list of all the values of the coin in the
future. The [read_coin] operation always returns the head of [bs] and the
[toss_coin] operation takes the [tail] of [bs]. *)

Definition new_coin: val :=
  λ: <>, (ref Pick, NewProph).

Definition read_coin : val := λ: "cp", !(Fst "cp").

Definition toss_coin : val :=
  λ: "cp",
  let: "c" := Fst "cp" in
  let: "p" := Snd "cp" in
  let: "r" := Pick in
  "c" <- "r";; (resolve_proph: "p" to: "r");; #().

Section proof.
  Context `{!heapGS Σ, !heapES Σ, !prophES Σ}.
  Let Ψ : iEff Σ := HEAP <+> PROPH.

  Definition prophecy_to_list_bool (vs : list (val*val)) : list bool :=
    (λ v, bool_decide (v = (#(),#true))) <$> vs.

  Definition coin (cp : val) (bs : list bool) : iProp Σ :=
    ∃ (c p : Z) (vs : list (val*val)),
       ⌜cp = (#c, #p)%V⌝ ∗
       ⌜bs ≠ []⌝ ∗ ⌜tail bs = prophecy_to_list_bool vs⌝ ∗
       proph p vs ∗
       from_option (λ b : bool, c ↦ #b) (∃ b : bool, c ↦ #b) (head bs).

  Lemma new_coin_spec W :
    {{{ True }}} new_coin #() @ W <|Ψ|> {{{ c bs, RET c; coin c bs }}}.
  Proof.
    iIntros (? Φ ?%activate) "_ HΦ".
    ewp_lam. ewp_pures.
    ewp_apply (ewp_new_proph with "[//]") as (vs p) "Hp !>".
    ewp_pures.
    ewp_apply ewp_pick as (b) "!>".
    ewp_alloc c as "Hc".
    ewp_pures. iModIntro. iApply ("HΦ" $! _ (b :: prophecy_to_list_bool vs)).
    rewrite /coin. eauto 8 with iFrame.
  Qed.

  Lemma read_coin_spec cp bs W :
    {{{ coin cp bs }}}
      read_coin cp @ W <|Ψ|>
    {{{b bs', RET #b; ⌜bs = b :: bs'⌝ ∗ coin cp bs }}}.
  Proof.
    iIntros (? Φ ?%activate) "Hc HΦ".
    iDestruct "Hc" as (c p vs -> ? ?) "[Hp Hb]".
    destruct bs as [|b bs]; simplify_eq/=.
    ewp_lam. ewp_pures.
    ewp_load. iModIntro.
    iApply "HΦ"; iSplitR; first done.
    rewrite /coin; eauto 8 with iFrame.
  Qed.

  Lemma toss_coin_spec cp bs W :
    {{{ coin cp bs }}}
      toss_coin cp @ W <| Ψ |>
    {{{b bs', RET #(); ⌜bs = b :: bs'⌝ ∗ coin cp bs' }}}.
  Proof.
    iIntros (? Φ ?%activate) "Hc HΦ".
    iDestruct "Hc" as (c p vs -> ? ?) "[Hp Hb]".
    destruct bs as [|b bs]; simplify_eq/=.
    ewp_lam. ewp_pures.
    ewp_apply ewp_pick as (r) "!>".
    ewp_pures.
    ewp_store.
    ewp_pures.
    ewp_apply (ewp_resolve_proph with "Hp") as (vs') "[-> Hp] !>".
    ewp_pures. iModIntro.
    iApply "HΦ". iSplitR; first done.
    destruct r; rewrite /coin; eauto 8 with iFrame.
  Qed.
End proof.
