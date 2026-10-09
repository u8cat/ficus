(* lib.v *)
(* This file is originally part of Hazel (lib/lib.v), and it is now part of
   Ficus.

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

(* This theory introduces general definitions and their related lemmas. *)

From stdpp Require Import base.

(* -------------------------------------------------------------------------- *)
(** * Definitions. *)

(* [DecRange f] holds if the image of [f : A → B], the set [f(A)], enjoys
   decidable membership. *)
Class DecRange `{Equiv A, Equiv B} (f : A → B) :=
  dec_range b : {a | b ≡ f a} + {∀ a, b ≢ f a}.

(* A _marker_ [f] is an injective function whose image enjoys decidable
   membership. *)
Class Marker `{Equiv A, Equiv B} (f : A → B) := {
  marker_inj : Inj (≡) (≡) f;
  marker_dec_range : DecRange f;
}.

(* [DisjRange f g] holds if the images of [f] and [g] are disjoint. *)
Class DisjRange {A} `{Equiv B} (f g : A → B) : Prop :=
  disj_range a a' : f a ≢ g a'.


(* -------------------------------------------------------------------------- *)
(** * Properties. *)

(* An alternative characterization of markers. *)
Lemma marker_dec_range'
  `{Equiv A, Equiv B, !Symmetric (≡@{B}), !Transitive (≡@{B})}
  (f : A → B) {Hf: Marker f} b :
  {a | b ≡ f a ∧ ∀ a', b ≡ f a' → a ≡ a'} + {∀ a, b ≢ f a}.
Proof.
  case (marker_dec_range b) as [(a & Ha)|Hb]; [left|right; apply Hb].
  exists a. split; [apply Ha|]. intros a' Ha'.
  apply marker_inj. transitivity b.
  { symmetry. apply Ha. } { apply Ha'. }
Qed.

(* The order of the arguments of [DisjRange] is not important. *)
Lemma DisjRange_comm {A} `{Equiv B, !Symmetric (≡@{B})}
  (f g : A → B) {Hfg: DisjRange f g} : DisjRange g f.
Proof. intros a a' Heq. apply (disj_range a' a). symmetry. apply Heq. Qed.

(* The composition of markers is a marker. *)
Global Instance compose_marker
  `{Equiv A, Equiv B, Equiv C, !Symmetric (≡@{C}), !Transitive (≡@{C})}
  (f : A → B) {Hf : Marker f}
  (g : B → C) {Hg : Marker g} {Hg' : Proper ((≡) ==> (≡)) g} :
    Marker (g ∘ f).
Proof.
  split; [|intro c].
  - apply (compose_inj _ (≡)); apply marker_inj.
  - case (marker_dec_range' g c) as [(b & [Hb Hb'])|Hc  ];[
    case (marker_dec_range    b) as [(a &  Ha)     |Hb''] |].
    { left. exists a. transitivity (g b). apply Hb. apply Hg'. apply Ha. }
    { right. intros a Hc. apply (Hb'' a). apply Hb'. apply Hc. }
    { right. intros a. apply Hc. }
Qed.

(* The pairwise composition of two pairs of functions with disjoint images
   is a pair of functions that also has disjoint image. *)
Global Instance compose_disj_range {A B} `{Equiv C}
  (f g : B → C) {Hfg: DisjRange f g} (h h' : A → B) : DisjRange (f ∘ h) (g ∘ h').
Proof. intros a a'. simpl. apply disj_range. Qed.

