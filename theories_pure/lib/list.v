(* This file is part of Ficus.

   Copyright (C) 2026 Zichen Zhang, Simon Oddershede Gregersen,
   and Joseph Tassarotti
   SPDX-License-Identifier: BSD-3-Clause OR LGPL-3.0-or-later *)

From stdpp Require Export list.

Section facts.
Context {A B : Type}.
Implicit Types (l m n : list A) (a b c : A).

Lemma prefix_fmap l1 l2 (f : A → B) :
  l1 `prefix_of` l2 →
  (f <$> l1) `prefix_of` (f <$> l2).
Proof.
  intros [l3 ->].
  rewrite fmap_app.
  apply prefix_app_r. done.
Qed.
End facts.
