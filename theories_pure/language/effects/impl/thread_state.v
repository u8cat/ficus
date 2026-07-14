From iris.proofmode Require Import base.
From pureficus.program_logic Require Import reasoning_rules.

Inductive thread_state := IsTermMain | IsMain | IsChild.
Global Instance thread_state_dec (tstate1 tstate2 : thread_state): Decision (tstate1 = tstate2).
Proof. solve_decision. Qed.

Definition is_main tstate :=
  match tstate with IsTermMain | IsMain => true | _ => false end.

(* With this encoding, we can use [-tstate] in program to change thread state to its
  terminated version. *)
Definition thread_state_to_lit (tstate : thread_state) : base_lit :=
  match tstate with
  | IsTermMain => LitInt (-1)
  | IsMain => LitInt 1
  | IsChild => LitInt 0
  end.
Global Arguments thread_state_to_lit : simpl never.
Global Instance thread_state_to_lit_inj : Inj (=) (=) thread_state_to_lit.
Proof. by intros [| |] [| |] ?. Qed.
Global Coercion thread_state_to_lit : thread_state >-> base_lit.
