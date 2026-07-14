(* state_reasoning.v *)

From stdpp Require Import gmap.
From iris.proofmode Require Import ltac_tactics.
From iris.algebra Require Import gmap excl_auth.
From iris.bi.lib Require Import fractional.
From stdpp Require Export namespaces.
From iris.program_logic Require Export weakestpre total_weakestpre.
From iris.program_logic Require Import ectx_lifting total_ectx_lifting.
From pureficus.program_logic Require Import weakest_precondition basic_reasoning_rules.
From pureficus.language Require Export peff_lang.

Set Default Proof Using "Type".

(* This type class formalizes the assumptions on the global list of cameras [Σ]. *)
Class heapGpreS Σ := {
  heap_GpreS_wupd :: wupdGpreS Σ;
  heap_GpreS_timereceipt :: timereceiptGpreS Σ;
  heap_GpreS_snapshot :: snapshotGpreS Σ;
}.

(* We provide an explicit instance of such a list [Σ]
   to make sure that we do not perform vacuous reasoning. *)
Definition heapΣ : gFunctors :=
  #[wupdΣ; timereceiptΣ; snapshotΣ].

Instance subG_heapPreG {Σ} : subG heapΣ Σ → heapGpreS Σ.
Proof. solve_inG. Qed.

(* This type class, in addition to formalizing which cameras are
   available in [Σ], includes fixed ghost cells, such as [γ_heap]
   and other ghost cells related to invariants. *)
Class heapGS Σ := HeapGS {
  (* [heapGS_wupdGS] is not an instance to ensure the canonicity of [wupdGS] instance *)
  heapGS_wupdGS : wupdGS Σ;
  heapGS_timereceiptGS : timereceiptGS Σ;
  heapGS_snapshotGS : snapshotGS Σ;
}.

Global Instance heapG_mirisG `{!heapGS Σ} : mirisGS Σ := {
  miris_wupdGS := heapGS_wupdGS;
  miris_timereceiptGS := heapGS_timereceiptGS;
  miris_snapshotGS := heapGS_snapshotGS;
}.
