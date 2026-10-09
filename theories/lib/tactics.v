(* Additional utility tactics *)
(* This file is part of Ficus.

   Copyright (C) 2025-2026 Zichen Zhang, Simon Oddershede Gregersen,
   and Joseph Tassarotti
   SPDX-License-Identifier: BSD-3-Clause OR LGPL-3.0-or-later *)


Local Ltac repeat_apply_until A B :=
  (B || (A; repeat_apply_until A B) ).

Tactic Notation "repeat_try" tactic(A) "until" tactic(B) :=
  repeat_apply_until ltac:(A) ltac:(B).

