(* nondet_run.v: the Ficus run-handler for the [nondet.Pick] effect (mirror of
   pureficus nondet_run.v). It resolves [EFF_PICK] by calling the *primitive*
   [Pick] (nondeterministic boolean) — there is no entropy list; the predetermined
   PureFicus counterpart consumes [encode_entropy b] instead.

   We [Require] (not [Import]) [nondet] so that the unqualified [Pick] keeps
   referring to the primitive (syntax constructor); the effect tag is
   [nondet.EFF_PICK]. *)

From iris.proofmode Require Import proofmode.
From ficus.program_logic Require Import reasoning_rules.
From ficus.language.effects Require nondet.

Local Definition go : val := rec: "go" "k" "r" :=
  shallow-try: "k" "r" with
    effect λ: "args" "k",
      let: "eff" := Fst "args" in
      if: "eff" = #nondet.EFF_PICK then
        "go" "k" Pick                       (* primitive Pick *)
      else
        "go" "k" (do: "args")
  | return λ: "res", "res"
  end.

Definition nondet_run : val := λ: "main", go "main" #().
