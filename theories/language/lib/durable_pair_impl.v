(* durable_pair_impl.v *)
(* This file is part of Ficus.

   Copyright (C) 2025-2026 Zichen Zhang, Simon Oddershede Gregersen,
   and Joseph Tassarotti
   SPDX-License-Identifier: BSD-3-Clause OR LGPL-3.0-or-later *)

From ficus.program_logic Require Import reasoning_rules.
From ficus.language.effects Require Import disk adisk crash dura.
From ficus.language Require Import spin_lock.

Existing Instance spin_lock.

Section impl.
  Context (ld l1 l2 : Z).

  (* The function should be executed during system setup *)
  Definition setup_durable_pair : val := λ: <>, DiskStore #ld #1.

  (* used during recovery *)
  Definition load_durable_pair : val := λ: <>,
    let: "l" := ref #() in
    "l" <- newlock #();;
    "l".

  Definition read_durable_pair : val := λ: "l",
    let: "lk" := !"l" in
    acquire "lk";;
    let: "activated" := (if: ADiskLoad #ld = #1 then #l1 else #l2) in
    let: "a0" := ADiskLoad "activated" in
    let: "a1" := ADiskLoad ("activated" + #1) in
    release "lk";;
    ("a0","a1").

  Definition write_durable_pair : val := λ: "l" "v",
    let: "lk" := !"l" in
    let: "b0" := "v".(Fst) in
    let: "b1" := "v".(Snd) in
    acquire "lk";;
    (if: ADiskLoad #ld = #1 then
      ADiskStore #l2 "b0";;
      ADiskStore #(l2+1) "b1";;
      ADiskBarrier;;
      ADiskStore #ld #2
    else
      ADiskStore #l1 "b0";;
      ADiskStore #(l1+1) "b1";;
      ADiskBarrier;;
      ADiskStore #ld #1);;
    ADiskBarrier;;
    release "lk".

  Definition xchg_durable_pair : val := λ: "l" "v",
    let: "lk" := !"l" in
    let: "b0" := "v".(Fst) in
    let: "b1" := "v".(Snd) in
    acquire "lk";;
    if: ADiskLoad #ld = #1 then
      let: "a0" := ADiskLoad #l1 in
      let: "a1" := ADiskLoad #(l1+1) in
      ADiskStore #l2 "b0";;
      ADiskStore #(l2+1) "b1";;
      ADiskBarrier;;
      ADiskStore #ld #2;;
      ADiskBarrier;;
      release "lk";;
      ("a0", "a1")
    else
      let: "a0" := ADiskLoad #l2 in
      let: "a1" := ADiskLoad #(l2+1) in
      ADiskStore #l1 "b0";;
      ADiskStore #(l1+1) "b1";;
      ADiskBarrier;;
      ADiskStore #ld #1;;
      ADiskBarrier;;
      release "lk";;
      ("a0", "a1").
End impl.
