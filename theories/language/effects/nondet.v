(* nondet.v: non-determinism as a [do:]-effect (mirror of pureficus nondet.v).

   This is the *effect-op* interface to non-determinism: a program performs
   [Pick] (a [do:] on tag [EFF_PICK]) and a handler resolves it. The Ficus
   run-handler [nondet_run] (effects/impl/nondet_run.v) resolves [EFF_PICK] by
   the *primitive* [Pick]; under the predetermined model the corresponding
   PureFicus handler consumes an entropy list. [nondet.Pick] (the effect op) is
   distinct from the primitive [Pick] (a syntax constructor). *)

From iris.proofmode Require Import proofmode.
From iris.bi Require Import derived_laws.
From ficus.program_logic Require Import reasoning_rules.

Definition EFF_PICK : Z := 0x2702edb1.

Definition Pick : val := λ: <>, do: (#EFF_PICK, #()).

Section protocol.
Context `{!heapGS Σ}.

Definition PICK : iEff Σ :=
  S! (PairV #EFF_PICK #()) {{ True }};
  << (b : bool) << R?(#b) {{ True }}.

Lemma PICK_eq v Φ : iEff_car PICK v Φ ⊣⊢
  ⌜ v = PairV #EFF_PICK #()⌝ ∗ (∀ b : bool, Φ #b).
Proof.
  rewrite /PICK (iEff_tele_eq' [tele] [tele _]) /=.
  iSplit.
  - iIntros "($ & _ & HΦ)" (b).
    iApply "HΦ". done.
  - iIntros "[$ HΦ]". iSplit; first done.
    iIntros (b) "_". iApply "HΦ".
Qed.

Global Instance tagged_pick : tagged_iEff PICK {[EFF_PICK]}.
Proof.
  constructor.
  iIntros (v Φ) "H".
  rewrite PICK_eq.
  iDestruct "H" as "[-> _]"; by iExists _, _.
Qed.
End protocol.
