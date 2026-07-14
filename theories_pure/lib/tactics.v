(* Additional utility tactics *)

Local Ltac repeat_apply_until A B :=
  (B || (A; repeat_apply_until A B) ).

Tactic Notation "repeat_try" tactic(A) "until" tactic(B) :=
  repeat_apply_until ltac:(A) ltac:(B).

