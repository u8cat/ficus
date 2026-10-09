(* Derived laws about arrays. *)
(* This file is adapted from Iris (heap_lang/derived_laws.v).

   Copyright: Iris developers and contributors
   Copyright (C) 2026 Zichen Zhang, Simon Oddershede Gregersen,
   and Joseph Tassarotti
   SPDX-License-Identifier: BSD-3-Clause OR LGPL-3.0-or-later *)

From iris.proofmode Require Import coq_tactics base ltac_tactics classes.
From iris.bi.lib Require Import fractional.
From ficus.program_logic Require Import reasoning_rules transformer.
From ficus.language.effects Require Export heap.

Definition array `{heapES Σ} l dq vs : iProp Σ :=
  [∗ list] i ↦ v ∈ vs, (l+i)%Z ↦{dq} v.
Notation "l ↦∗ dq vs" := (array l dq vs)
  (at level 20, dq custom dfrac  at level 1, format "l  ↦∗ dq  vs") : bi_scope.

Section lifting.
Context `{!heapGS Σ, !heapES Σ}.
Implicit Types P Q : iProp Σ.
Implicit Types Φ : val → iProp Σ.
Implicit Types v : val.
Implicit Types vs : list val.
Implicit Types l : Z.
Implicit Types sz off : nat.

Global Instance array_timeless l q vs : Timeless (array l q vs) := _.

Global Instance array_fractional l vs : Fractional (λ q, l ↦∗{#q} vs)%I := _.
Global Instance array_as_fractional l q vs :
  AsFractional (l ↦∗{#q} vs) (λ q, l ↦∗{#q} vs)%I q.
Proof. split; done || apply _. Qed.

Lemma array_nil l dq : l ↦∗{dq} [] ⊣⊢ emp.
Proof. by rewrite /array. Qed.

Lemma array_singleton l dq v : l ↦∗{dq} [v] ⊣⊢ l ↦{dq} v.
Proof. by rewrite /array /= right_id right_id. Qed.

Lemma array_app l dq vs ws :
  l ↦∗{dq} (vs ++ ws) ⊣⊢ l ↦∗{dq} vs ∗ (l + length vs) ↦∗{dq} ws.
Proof.
  rewrite /array big_sepL_app.
  setoid_rewrite Nat2Z.inj_add.
  by setoid_rewrite Z.add_assoc.
Qed.

Lemma array_cons l dq v vs : l ↦∗{dq} (v :: vs) ⊣⊢ l ↦{dq} v ∗ (l + 1) ↦∗{dq} vs.
Proof.
  rewrite /array big_sepL_cons right_id.
  setoid_rewrite <-Z.add_assoc.
  setoid_rewrite Nat2Z.inj_succ.
  by setoid_rewrite Z.add_1_l.
Qed.

Global Instance array_cons_frame l dq v vs R Q :
  Frame false R (l ↦{dq} v ∗ (l + 1) ↦∗{dq} vs) Q →
  Frame false R (l ↦∗{dq} (v :: vs)) Q | 2.
Proof. by rewrite /Frame array_cons. Qed.

Lemma update_array l dq vs off v :
  vs !! off = Some v →
  ⊢ l ↦∗{dq} vs -∗ ((l + off) ↦{dq} v ∗ ∀ v', (l + off) ↦{dq} v' -∗ l ↦∗{dq} <[off:=v']>vs).
Proof.
  iIntros (Hlookup) "Hl".
  rewrite -[X in (l ↦∗{_} X)%I](take_drop_middle _ off v); last done.
  iDestruct (array_app with "Hl") as "[Hl1 Hl]".
  iDestruct (array_cons with "Hl") as "[Hl2 Hl3]".
  assert (off < length vs) as H by (apply lookup_lt_is_Some; by eexists).
  rewrite length_take min_l; last by lia. iFrame "Hl2".
  iIntros (w) "Hl2".
  clear Hlookup. assert (<[off:=w]> vs !! off = Some w) as Hlookup.
  { apply list_lookup_insert_eq. lia. }
  rewrite -[in (l ↦∗{_} <[off:=w]> vs)%I](take_drop_middle (<[off:=w]> vs) off w Hlookup).
  iApply array_app. rewrite take_insert_ge; last by lia. iFrame.
  iApply array_cons. rewrite length_take min_l; last by lia. iFrame.
  rewrite drop_insert_lt; last by lia. done.
Qed.

(** * Rules for allocation *)
Lemma pointsto_seq_array l dq v n :
  ([∗ list] i ∈ seq 0 n, (l + (i : nat)) ↦{dq} v) ⊢
  l ↦∗{dq} replicate n v.
Proof.
  rewrite /array. iInduction n as [|n' IH] forall (l); simpl.
  { done. }
  iIntros "[$ Hl]". rewrite -fmap_S_seq big_sepL_fmap.
  setoid_rewrite Nat2Z.inj_succ. setoid_rewrite <-Z.add_1_l.
  setoid_rewrite Z.add_assoc. iApply "IH". done.
Qed.

Lemma ewp_allocN_meta v n W1 W2 :
  (0 < n)%Z →
  {{{ True }}} AllocN (Val $ LitV $ LitInt $ n) (Val v) @ W1, W2 <| ALLOCN_META |>
  {{{ l, RET LitV (LitInt l); l ↦∗ replicate (Z.to_nat n) v ∗
         [∗ list] i ∈ seq 0 (Z.to_nat n), meta_token (l + (i : nat))%Z ⊤ }}}.
Proof.
  iIntros (? Ψ Φ ?%activate) "_ HΦ".
  ewp_apply (ewp_allocN_meta_seq); [done..|].
  iIntros (l) "Hls".
  iApply "HΦ".
  rewrite big_sepL_sep pointsto_seq_array //.
Qed.

Lemma ewp_allocN_meta_vec v n W1 W2 :
  (0 < n)%Z →
  {{{ True }}}
    AllocN #n v @ W1, W2 <| ALLOCN_META |>
  {{{ l, RET #l; l ↦∗ vreplicate (Z.to_nat n) v ∗
         [∗ list] i ∈ seq 0 (Z.to_nat n), meta_token (l + (i : nat))%Z ⊤ }}}.
Proof.
  iIntros (Hzs Ψ Φ ?%activate) "_ HΦ".
  iApply ewp_allocN_meta; [ lia | done | .. ].
  iIntros "!>" (l) "[Hl Hm]". iApply "HΦ". rewrite vec_to_list_replicate. iFrame.
Qed.

Lemma ewp_allocN v n W1 W2 :
  (0 < n)%Z →
  {{{ True }}} AllocN (Val $ LitV $ LitInt $ n) (Val v) @ W1, W2 <| ALLOCN |>
  {{{ l, RET LitV (LitInt l); l ↦∗ replicate (Z.to_nat n) v }}}.
Proof.
  iIntros (? Ψ Φ ?%activate) "_ HΦ".
  ewp_apply ewp_allocN_seq; [done..|].
  iIntros (l) "Hls".
  iApply "HΦ".
  rewrite pointsto_seq_array //.
Qed.

Lemma ewp_allocN_vec v n W1 W2 :
  (0 < n)%Z →
  {{{ True }}}
    AllocN #n v @ W1, W2 <| ALLOCN |>
  {{{ l, RET #l; l ↦∗ vreplicate (Z.to_nat n) v }}}.
Proof.
  iIntros (Hzs Ψ Φ ?%activate) "_ HΦ".
  iApply ewp_allocN; [ lia | done | .. ].
  iIntros "!>" (l) "Hl". iApply "HΦ". rewrite vec_to_list_replicate. iFrame.
Qed.

(** * Rules for accessing array elements *)
Lemma ewp_load_offset l dq off vs v W1 W2 :
  vs !! off = Some v →
  {{{ ▷ l ↦∗{dq} vs }}} ! #(l + off) @ W1, W2 <| LOAD |> {{{ RET v; l ↦∗{dq} vs }}}.
Proof.
  iIntros (Hlookup Ψ Φ ?%activate) "Hl HΦ".
  iDestruct (update_array l _ _ _ _ Hlookup with "Hl") as "[Hl1 Hl2]".
  ewp_load. iApply "HΦ".
  iDestruct ("Hl2" $! v) as "Hl2". rewrite list_insert_id; last done.
  iApply "Hl2". iApply "Hl1".
Qed.

Lemma ewp_load_offset_vec l dq sz (off : fin sz) (vs : vec val sz) W1 W2 :
  {{{ ▷ l ↦∗{dq} vs }}} ! #(l + off) @ W1, W2 <| LOAD |> {{{ RET vs !!! off; l ↦∗{dq} vs }}}.
Proof. apply ewp_load_offset. by apply vlookup_lookup. Qed.

Lemma ewp_store_offset l off vs v W1 W2 :
  is_Some (vs !! off) →
  {{{ ▷ l ↦∗ vs }}} #(l + off) <- v @ W1, W2 <| STORE |> {{{ RET #(); l ↦∗ <[off:=v]> vs }}}.
Proof.
  iIntros ([w Hlookup] Ψ Φ ?%activate) "Hl HΦ".
  iDestruct (update_array l _ _ _ _ Hlookup with "Hl") as "[Hl1 Hl2]".
  ewp_store.
  iApply "HΦ". iApply "Hl2". iApply "Hl1".
Qed.

Lemma ewp_store_offset_vec l sz (off : fin sz) (vs : vec val sz) v W1 W2 :
  {{{ ▷ l ↦∗ vs }}} #(l + off) <- v @ W1, W2 <| STORE |> {{{ RET #(); l ↦∗ vinsert off v vs }}}.
Proof.
  setoid_rewrite vec_to_list_insert. apply ewp_store_offset.
  eexists. by apply vlookup_lookup.
Qed.
End lifting.

Global Typeclasses Opaque array.

Section proofmode.
  Context `{!heapGS Σ,!heapES Σ}.
  Implicit Types Φ : val → iProp Σ.
  Implicit Types Ψ : iEff Σ.
  Implicit Types Δ : envs (uPredI (iResUR Σ)).
  Implicit Types v : val.

  Lemma tac_ewp_allocN_meta Δ Δ' Ψ W1 `{!LiftProtocol Ψ ALLOCN_META W_end Ψ' Post} W2 i K `{!NeutralEctx K} (n : Z) v Φ :
    MaybeIntoLaterNEnvs 1 Δ Δ' → (0 < n)%Z →
    (∀ l,
      match envs_app false (Esnoc Enil i (l ↦∗ replicate (Z.to_nat n) v ∗ [∗ list] i ∈ seq 0 (Z.to_nat n), meta_token (l + (i : nat))%Z ⊤)) Δ' with
      | Some Δ'' =>
        envs_entails Δ'' (|=⟨W1,(if W_end is Some W then W else W1)⟩=>Post (EWP fill K (Val $ LitV l) @ (if W_end is Some W then W else W1), W2 <|Ψ|> {{ Φ }})%I)
      | None => False
      end) →
    envs_entails Δ (EWP fill K (AllocN #n (Val v)) @ W1, W2 <|Ψ|> {{ Φ }}).
  Proof.
    pose proof (lift_protocol_le Ψ ALLOCN_META).
    rewrite envs_entails_unseal=> ? Hn HΔ.
    rewrite -(ewp_bind K (if W_end is Some W then W else W1)); last done. eapply (bi.wand_apply (True) (▷_)). {
      apply bi.wand_entails.
      iIntros "H1 H2".
      iApply lift_ewp.
      { by destruct W_end. }
      iApply ewp_allocN_meta; [done..|].
      iApply "H2".
    }
    rewrite left_id into_laterN_env_sound; apply bi.later_mono, bi.forall_intro=> l.
    specialize (HΔ l).
    destruct (envs_app _ _ _) as [Δ''|] eqn:HΔ'; [ | contradiction ].
    rewrite envs_app_sound //; simpl.
    apply bi.wand_intro_l. rewrite right_id bi.wand_elim_r.
    by iIntros "H"; iStopProof.
  Qed.

  Lemma tac_ewp_allocN Δ Δ' Ψ W1 `{!LiftProtocol Ψ ALLOCN W_end Ψ' Post} W2 i K `{!NeutralEctx K} (n : Z) v Φ :
    MaybeIntoLaterNEnvs 1 Δ Δ' → (0 < n)%Z →
    (∀ l,
      match envs_app false (Esnoc Enil i (l ↦∗ replicate (Z.to_nat n) v)) Δ' with
      | Some Δ'' =>
        envs_entails Δ'' (|=⟨W1,(if W_end is Some W then W else W1)⟩=>Post (EWP fill K (Val $ LitV l) @ (if W_end is Some W then W else W1), W2 <|Ψ|> {{ Φ }})%I)
      | None => False
      end) →
    envs_entails Δ (EWP fill K (AllocN #n (Val v)) @ W1, W2 <|Ψ|> {{ Φ }}).
  Proof.
    pose proof (lift_protocol_le Ψ ALLOCN).
    rewrite envs_entails_unseal=> ? Hn HΔ.
    rewrite -(ewp_bind K (if W_end is Some W then W else W1)); last done. eapply (bi.wand_apply (True) (▷_)). {
      apply bi.wand_entails.
      iIntros "H1 H2".
      iApply lift_ewp.
      { by destruct W_end. }
      iApply ewp_allocN; [done..|].
      iApply "H2".
    }
    rewrite left_id into_laterN_env_sound; apply bi.later_mono, bi.forall_intro=> l.
    specialize (HΔ l).
    destruct (envs_app _ _ _) as [Δ''|] eqn:HΔ'; [ | contradiction ].
    rewrite envs_app_sound //; simpl.
    apply bi.wand_intro_l. rewrite right_id bi.wand_elim_r.
    by iIntros "H"; iStopProof.
  Qed.
End proofmode.

Tactic Notation "ewp_allocN" ident(l) "as" constr(H) :=
  let Htmp := iFresh in
  let finish _ :=
    first [intros l | fail 1 "ewp_allocN:" l "not fresh"];
    lazymatch goal with
    | |- False => fail 1 "ewp_allocN:" H "not fresh"
    | _ => simpl; iDestructHyp Htmp as H
    end in
  ewp_pures;
  lazymatch goal with
  | |- envs_entails _ (ewp_def ?W1 ?W2 ?e ?Ψ ?ϕ) =>
    first
      [reshape_expr_greatest e ltac:(fun K e' =>
        eapply (tac_ewp_allocN _ _ Ψ W1 W2 Htmp K))
      |fail 1 "ewp_allocN: cannot find 'AllocN' in" e];
      [tc_solve
      |try lia
      |finish (); try iModIntro; try ewp_value]
  | _ => fail "ewp_allocN: not an 'ewp'"
  end.

Tactic Notation "ewp_allocN" ident(l) "as" constr(H1) constr(H2) :=
  let Htmp := iFresh in
  let H := eval lazy in ("[" ++ H1 ++ " " ++ H2 ++ "]" )%string in
  let finish _ :=
    first [intros l | fail 1 "ewp_allocN:" l "not fresh"];
    lazymatch goal with
    | |- False => fail 1 "ewp_allocN:" H "not fresh"
    | _ => simpl; iDestructHyp Htmp as H
    end in
  ewp_pures;
  lazymatch goal with
  | |- envs_entails _ (ewp_def ?W1 ?W2 ?e ?Ψ ?ϕ) =>
    first
      [reshape_expr_greatest e ltac:(fun K e' =>
        eapply (tac_ewp_allocN_meta _ _ Ψ W1 W2 Htmp K))
      |fail 1 "ewp_allocN: cannot find 'AllocN' in" e];
      [tc_solve
      |try lia
      |finish (); try iModIntro; try ewp_value]
  | _ => fail "ewp_allocN: not an 'ewp'"
  end.
