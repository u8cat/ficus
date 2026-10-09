(* This file is originally part of Iris (heap_lang/lib/increment.v), and it
   has been modified for Ficus.

   Copyright: Iris developers and contributors
   Copyright (C) 2026 Zichen Zhang, Simon Oddershede Gregersen,
   and Joseph Tassarotti
   SPDX-License-Identifier: BSD-3-Clause OR LGPL-3.0-or-later *)

From iris.bi.lib Require Import fractional.
From iris.proofmode Require Import proofmode.
From ficus.program_logic Require Export reasoning_rules atomic.
From ficus.language.effects Require Export atomheap atom.
From ficus.language.worlds Require Export invariants.
From ficus.language Require Import par.

(** Show that implementing fetch-and-add on top of CAS preserves logical
atomicity. *)

(** First: logically atomic increment directly on top of the physical heap. *)

Section increment_physical.
  Context `{!heapGS Σ, !heapES Σ, !invES Σ}.

  Definition incr_phy : val :=
    rec: "incr" "l" :=
       let: "oldv" := !"l" in
       if: CAS "l" "oldv" ("oldv" + #1)
         then "oldv" (* return old value if success *)
         else "incr" "l".

  Lemma incr_phy_spec (l: Z) Ψ Φ `{!TCEffLe (ATOM (InvEn ⊤) CAS_HEAP) Ψ} :
    AU <{ ∃∃ (v : Z), l ↦ #v }> @ InvEn ⊤, InvEn ∅ <{ l ↦ #(v + 1), COMM Φ #v }> -∗
    EWP incr_phy #l @ InvEn ⊤ <| Ψ |> {{ Φ }}.
  Proof.
    protocol_parameter Ψ.
    iIntros "AU". iLöb as "IH". ewp_lam.
    (* [iMod] knows how to eliminate [AU] assertions. They are mask-changing
    though so we first need to bind to make sure we have an atomic expression.
    Out of the [AU], we then get the atomic precondition as well as the
    closing updates. There's two closing updates, one to "abort" the update
    and one to "commit"; in this case, we only need the "abort". *)
    ewp_bind (!_)%E. iMod "AU" as (v) "[Hl [Hclose _]]".
    ewp_load. iMod ("Hclose" with "Hl") as "AU".
    iModIntro. ewp_pures.
    (* As above, but this time we need both the "abort" and "commit" updates. *)
    ewp_bind (CmpXchg _ _ _)%E. iMod "AU" as (w) "[Hl Hclose]".
    destruct (decide (#v = #w)) as [[= ->]|Hx].
    - ewp_cmpxchg_suc. iDestruct "Hclose" as "[_ Hclose]". iMod ("Hclose" with "Hl") as "HΦ".
      iModIntro. ewp_pures. done.
    - ewp_cmpxchg_fail. iDestruct "Hclose" as "[Hclose _]". iMod ("Hclose" with "Hl") as "AU".
      iModIntro. ewp_pures. iApply "IH". done.
  Qed.
End increment_physical.

(* We didn't port the implementation for an arbitrary logically atomic heap
  because our atomHeap has already modeled an arbitrary atomic heap. *)
