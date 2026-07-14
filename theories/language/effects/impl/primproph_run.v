(* primproph_run.v: the Ficus run-handler for the [primproph.Observe] effect
   (mirror of pureficus primproph_run.v). It resolves [EFF_OBSERVE] by calling
   the *primitive* [Observe] (which records the observation); the predetermined
   PureFicus counterpart emits a [Label] instead. Both resume the continuation
   with [#()].

   We [Require] (not [Import]) [primproph] so the unqualified [Observe] keeps
   referring to the primitive (syntax constructor); the tag is
   [primproph.EFF_OBSERVE]. *)

From iris.proofmode Require Import proofmode.
From ficus.program_logic Require Import reasoning_rules.
From ficus.language.effects Require primproph.

Definition primproph_run : val := λ: "main",
  deep-try: "main" #() with
    effect λ: "args" "k",
      let: "eff" := Fst "args" in
      if: "eff" = #primproph.EFF_OBSERVE then
        (let: "v" := Snd "args" in Observe "v";; "k" #())   (* primitive Observe *)
      else
        "k" (do: "args")
  | return λ: "res", "res"
  end.
