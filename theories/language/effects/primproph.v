(* primproph.v: primitive prophecy as a [do:]-effect (mirror of pureficus
   primproph.v).

   The *effect-op* interface to prophecy: a program performs [Observe v] (a [do:]
   on tag [EFF_OBSERVE]) and a handler resolves it. The Ficus run-handler
   [primproph_run] (effects/impl/primproph_run.v) resolves [EFF_OBSERVE] by the
   *primitive* [Observe]; the PureFicus counterpart emits a [Label]. [Observe]
   (the effect op) is distinct from the primitive [Observe] (a syntax
   constructor). We reuse Ficus's [primitive_proph] (the resource of the
   primitive [Observe]) in the protocol. *)

From iris.proofmode Require Import proofmode.
From ficus.program_logic Require Import reasoning_rules.

Definition EFF_OBSERVE : Z := 0xa319ea63.

Definition Observe : val := λ: "v", do: (#EFF_OBSERVE, "v").

Section protocol.
Context `{!heapGS Σ}.

Definition OBSERVE : iEff Σ :=
  >> v vs >> S! (PairV #EFF_OBSERVE v) {{ primitive_proph vs }};
  << vs' << R?(#()) {{ ⌜ vs = v :: vs' ⌝ ∗ primitive_proph vs' }}.

Lemma OBSERVE_eq v Φ : iEff_car OBSERVE v Φ ⊣⊢
  (∃ w vs, ⌜ v = PairV #EFF_OBSERVE w ⌝ ∗ primitive_proph vs ∗
    (∀ vs', ⌜ vs = w :: vs' ⌝ ∗ primitive_proph vs' -∗ Φ #())).
Proof. by rewrite /OBSERVE (iEff_tele_eq' [tele _ _] [tele _]). Qed.

Global Instance tagged_observe : tagged_iEff OBSERVE {[EFF_OBSERVE]}.
Proof.
  constructor.
  iIntros (v Φ) "H".
  rewrite OBSERVE_eq.
  iDestruct "H" as (??) "[-> _]".
  by iExists _, _.
Qed.
End protocol.
