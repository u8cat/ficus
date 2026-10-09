(* properties.v *)
(* This file is originally part of Hazel (language/properties.v), and it is
   now part of Ficus.

   Copyright (C) 2020-2024 Paulo Emílio de Vilhena and François Pottier
   SPDX-License-Identifier: LGPL-3.0-or-later

   Ficus is free software: you can redistribute it and/or modify it under
   the terms of the GNU Lesser General Public License as published by the
   Free Software Foundation, either version 3 of the License, or (at your
   option) any later version.

   Ficus is distributed in the hope that it will be useful, but WITHOUT ANY
   WARRANTY; without even the implied warranty of MERCHANTABILITY or FITNESS
   FOR A PARTICULAR PURPOSE. See the GNU Lesser General Public License for
   more details.

   You should have received a copy of the GNU Lesser General Public License
   along with Ficus. If not, see <https://www.gnu.org/licenses/>. *)

(* This file collects general facts about [peff_lang] and its
   related definitions. *)

From pureficus.lib Require Export lib.
From pureficus.language Require Import syntax.

(* ========================================================================== *)
(** * Markers. *)

(* We prove that [InjLV] and [InjRV] form a pair of markers with
   disjoint range. *)

Instance InjLV_inj : Inj (=) (=) InjLV.
Proof. intros ??. by inversion 1. Qed.
Instance InjRV_inj : Inj (=) (=) InjRV.
Proof. intros ??. by inversion 1. Qed.

Instance InjLV_dec_range : DecRange InjLV.
Proof. intros v. case v; try (right; by inversion 1); left; by eexists. Qed.
Instance InjRV_dec_range : DecRange InjRV.
Proof. intros v. case v; try (right; by inversion 1); left; by eexists. Qed.

Lemma InjLV_case v : {w | v = InjLV w} + {∀ w, v ≠ InjLV w}.
Proof. by apply dec_range. Qed.
Lemma InjRV_case v : {w | v = InjRV w} + {∀ w, v ≠ InjRV w}.
Proof. by apply dec_range. Qed.

Instance InjLV_marker : Marker InjLV.
Proof. split. { by apply InjLV_inj. } { by apply InjLV_dec_range. } Qed.
Instance InjRV_marker : Marker InjRV.
Proof. split. { by apply InjRV_inj. } { by apply InjRV_dec_range. } Qed.

Instance InjLV_InjRV_disj_range : DisjRange InjLV InjRV.
Proof. by intros ?. Qed.
Instance InjRV_InjLV_disj_range : DisjRange InjRV InjLV.
Proof. by intros ?. Qed.
