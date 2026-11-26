(* invariants.v *)
(* This file is adapted from Iris (base_logic/lib/wsat.v,
   base_logic/lib/invariants.v).

   Copyright: Iris developers and contributors
   Copyright (C) 2025-2026 Zichen Zhang, Simon Oddershede Gregersen,
   and Joseph Tassarotti
   SPDX-License-Identifier: BSD-3-Clause OR LGPL-3.0-or-later *)

From stdpp Require Export namespaces.
From iris.proofmode Require Import proofmode.
From iris.algebra Require Import gmap_view gset coPset.
From pureficus.program_logic Require Export wupd.

Class invEpreS (Σ: gFunctors) := {
  #[local] invEpreS_inG :: inG Σ (gmap_viewR positive (agreeR $ laterO (iPropO Σ)));
  #[local] invEpreS_enabled :: inG Σ coPset_disjR;
  #[local] invEpreS_disabled :: inG Σ (gset_disjR positive);
}.

Class invES (Σ: gFunctors) := {
  #[local] invES_inG :: invEpreS Σ;
  invariant_name : gname;
  inv_enabled_name : gname;
  inv_disabled_name : gname;
}.

Definition invEΣ : gFunctors := #[GFunctor (gmap_viewRF positive (agreeRF $ laterOF idOF));
  GFunctor coPset_disjR; GFunctor (gset_disjR positive)].

Global Instance subG_invEΣ {Σ} : subG invEΣ Σ → invEpreS Σ.
Proof. solve_inG. Qed.

(* ==================================================================*)
(* Invariants *)

Section definition.
  Context `{!wupdGS Σ, !invES Σ}.

  Definition ownE E : iProp Σ :=
    own inv_enabled_name (CoPset E).

  Definition ownD E : iProp Σ :=
    own inv_disabled_name (GSet E).

  Definition ownI (i : positive) (P : iProp Σ) : iProp Σ :=
    own invariant_name
      (gmap_view_frag i DfracDiscarded (to_agree $ Next P)).

  Global Instance ownI_contractive i : Contractive (ownI i).
  Proof. solve_contractive. Qed.
  Global Instance ownI_ne i : NonExpansive (ownI i).
  Proof. apply: contractive_ne. Qed.
  Global Instance ownI_proper i : Proper ((≡) ==> (≡)) (ownI i).
  Proof. apply: ne_proper. Qed.
  Global Instance ownI_persistent i P : Persistent (ownI i P).
  Proof. rewrite /ownI. apply _. Qed.

  Definition W_INV : iWorld Σ :=
  IWorld (locked (∃ I : gmap positive (iProp Σ),
    own invariant_name
      (gmap_view_auth (DfracOwn 1) (to_agree <$> (Next <$> I))) ∗
    [∗ map] i ↦ Q ∈ I, ▷ Q ∗ ownD {[i]} ∨ ownE {[i]}))%I.

  Definition W_INV_TKN E : iWorld Σ := IWorld (ownE E).

  Definition InvEn E : iWorld Σ := W_INV<+>W_INV_TKN E.

  Local Definition inv_def (N : namespace) (P : iProp Σ) : iProp Σ :=
    □ ∀ E, ⌜↑N ⊆ E⌝ → |=⟨InvEn E,InvEn (E∖↑N)⟩=>
      ▷ P ∗ (▷ P =⟨InvEn (E ∖ ↑N),InvEn E⟩=∗ True).
  Local Definition inv_aux : seal (@inv_def). Proof. by eexists. Qed.
  Definition inv := inv_aux.(unseal).
  Local Definition inv_unseal : @inv = @inv_def := inv_aux.(seal_eq).
End definition.

Global Typeclasses Opaque ownE.
Global Typeclasses Opaque ownD.
Global Typeclasses Opaque ownI.
Global Instance: Params (@ownE) 3 := {}.
Global Instance: Params (@ownD) 3 := {}.
Global Instance: Params (@ownI) 3 := {}.
Global Instance: Params (@inv) 4 := {}.

(* -------------------------------------------------------------------------- *)
(** Laws on own. *)
Section own_laws.
  Context `{!invES Σ}.

  Global Instance ownE_timeless E : Timeless (ownE E).
  Proof. rewrite /ownE. apply _. Qed.
  Global Instance ownE_empty_persistent : Persistent (ownE ∅).
  Proof. rewrite /ownE; apply _. Qed.

  Lemma ownE_disjoint E1 E2 : ownE E1 -∗ ownE E2 -∗ ⌜E1 ## E2⌝.
  Proof.
    iApply bi.wand_intro_r.
    rewrite /ownE -own_op own_valid -coPset_disj_valid_op. by iIntros (?).
  Qed.

  Lemma ownE_union E1 E2 :
    E1 ## E2 → ownE (E1 ∪ E2) ⊣⊢ ownE E1 ∗ ownE E2.
  Proof.
    intros ?. by rewrite /ownE -own_op coPset_disj_union.
  Qed.

  Lemma W_INV_TKN_union E1 E2 :
    E1 ## E2 → W_INV_TKN (E1∪E2) ≡ (W_INV_TKN E1 <+> W_INV_TKN E2)%iworld.
  Proof.
    intros ?. iSplit; rewrite iWorld_sum_sep /W_INV_TKN /=; rewrite ownE_union; auto.
  Qed.

  Lemma ownE_acc {E1} E2 :
    E2 ⊆ E1 → ownE E1 -∗ ownE E2 ∗ (ownE E2 -∗ ownE E1).
  Proof.
    intros HF. assert (E1 = E2 ∪ (E1 ∖ E2)) as -> by exact: union_difference_L.
    rewrite ownE_union; last by set_solver+. iIntros "[$ $]". auto.
  Qed.

  Lemma ownE_singleton_exclusive i : ownE {[i]} ∗ ownE {[i]} ⊢ False.
  Proof. iIntros "[H1 H2]". iDestruct (ownE_disjoint with "H1 H2") as %?. set_solver. Qed.

  Lemma ownE_empty : ⊢ |==> ownE ∅.
  Proof. apply own_unit. Qed.

  Global Instance ownD_timeless E : Timeless (ownD E).
  Proof. rewrite /ownD. apply _. Qed.
  Global Instance ownD_empty_persistent : Persistent (ownD ∅).
  Proof. rewrite /ownD; apply _. Qed.

  Lemma ownD_disjoint E1 E2 : ownD E1 -∗ ownD E2 -∗ ⌜E1 ## E2⌝.
  Proof.
    iApply bi.wand_intro_r.
    rewrite /ownD -own_op own_valid -gset_disj_valid_op. by iIntros (?).
  Qed.

  Lemma ownD_union E1 E2 :
    E1 ## E2 → ownD (E1 ∪ E2) ⊣⊢ ownD E1 ∗ ownD E2.
  Proof.
    intros ?. by rewrite /ownD -own_op gset_disj_union.
  Qed.

  Lemma ownD_singleton_exclusive i : ownD {[i]} ∗ ownD {[i]} ⊢ False.
  Proof. iIntros "[H1 H2]". iDestruct (ownD_disjoint with "H1 H2") as %?. set_solver. Qed.

  Lemma ownD_empty : ⊢ |==> ownD ∅.
  Proof. apply own_unit. Qed.

  Lemma ownD_alloc_strong (P : positive → Prop) : (∀ E : gset positive, ∃ i, (i∉E) ∧ P i) → ⊢ |==> ∃ i, ⌜P i⌝ ∗ ownD {[i]}.
  Proof.
    intros Hfresh.
    iMod (own_unit (gset_disjUR positive) inv_disabled_name) as "HD".
    iMod (own_updateP with "[$]") as "HD".
    { apply (gset_disj_alloc_empty_updateP_strong' P).
      intros E. apply Hfresh. }
    iDestruct "HD" as (X) "[Hi HD]".
    iDestruct "Hi" as %(i & -> & HIi).
    rewrite /ownD. by iFrame.
  Qed.
End own_laws.

Section world.
  Context `{!wupdGS Σ, !invES Σ}.

  Lemma invariant_lookup (I : gmap positive (iProp Σ)) i P :
    own invariant_name (gmap_view_auth (DfracOwn 1) (to_agree <$> (Next <$> I))) ∗
    own invariant_name (gmap_view_frag i DfracDiscarded (to_agree $ Next P)) ⊢
    ∃ Q, ⌜I !! i = Some Q⌝ ∗ ▷ (Q ≡ P).
  Proof.
    rewrite -own_op own_valid gmap_view_both_validI_total.
    iIntros "[%Q' (_& _ & HQ' & Hval & Hincl)]". rewrite !lookup_fmap.
    case: (I !! i)=> [Q|] /=; last first.
    { iDestruct "HQ'" as %?. done. }
    iDestruct "HQ'" as %[= <-]. iExists Q; iSplit; first done.
    rewrite to_agree_includedI internal_eq_sym -later_equivI. done.
  Qed.

  Lemma ownI_open i P : iWorld_car W_INV ∗ ownI i P ∗ ownE {[i]} ⊢ iWorld_car W_INV ∗ ▷ P ∗ ownD {[i]}.
  Proof.
    rewrite /ownI /W_INV -lock /=.
    iIntros "(Hw & Hi & HiE)". iDestruct "Hw" as (I) "[Hw HI]".
    iDestruct (invariant_lookup I i P with "[$]") as (Q ?) "#HPQ".
    iDestruct (big_sepM_delete _ _ i with "HI") as "[[[HQ $]|HiE'] HI]"; eauto.
    - iSplitR "HQ"; last by iNext; iRewrite -"HPQ".
      iExists I. iFrame "Hw". iApply (big_sepM_delete _ _ i); eauto.
      iFrame "HI"; eauto.
    - iDestruct (ownE_singleton_exclusive with "[$HiE $HiE']") as %[].
  Qed.
  Lemma ownI_close i P : iWorld_car W_INV ∗ ownI i P ∗ ▷ P ∗ ownD {[i]} ⊢ iWorld_car W_INV ∗ ownE {[i]}.
  Proof.
    rewrite /ownI /W_INV -lock /=.
    iIntros "(Hw & Hi & HP & HiD)". iDestruct "Hw" as (I) "[Hw HI]".
    iDestruct (invariant_lookup with "[$]") as (Q ?) "#HPQ".
    iDestruct (big_sepM_delete _ _ i with "HI") as "[[[HQ ?]|$] HI]"; eauto.
    - iDestruct (ownD_singleton_exclusive with "[$]") as %[].
    - iExists I. iFrame "Hw". iApply (big_sepM_delete _ _ i); eauto.
      iFrame "HI". iLeft. iFrame "HiD". by iNext; iRewrite "HPQ".
  Qed.

  Lemma ownI_alloc φ P :
    (∀ E : gset positive, ∃ i, (i ∉ E) ∧ φ i) →
    iWorld_car W_INV ∗ ▷ P ==∗ ∃ i, ⌜φ i⌝ ∗ iWorld_car W_INV ∗ ownI i P.
  Proof.
    iIntros (Hfresh) "[Hw HP]". rewrite /W_INV -lock /=.
    iDestruct "Hw" as (I) "[Hw HI]".
    iMod (ownD_alloc_strong (λ i, I !! i = None ∧ φ i)) as (i) "[%HIi HD]". {
      intros E. destruct (Hfresh (E ∪ dom I))
        as (i & [? HIi%not_elem_of_dom]%not_elem_of_union & ?); eauto. }
    destruct HIi as [HIi ?].
    iMod (own_update with "Hw") as "[Hw HiP]".
    { eapply (gmap_view_alloc _ i DfracDiscarded (to_agree _)); [|done..].
      by rewrite /= !lookup_fmap HIi. }
    iModIntro; iExists i;  iSplit; [done|]. rewrite /ownI; iFrame "HiP".
    iExists (<[i:=P]>I); iSplitL "Hw".
    { by rewrite !fmap_insert. }
    iApply (big_sepM_insert _ I); first done.
    iFrame "HI". iLeft. by iFrame.
  Qed.

  Lemma ownI_alloc_open φ P :
    (∀ E : gset positive, ∃ i, (i ∉ E) ∧ φ i) →
    iWorld_car W_INV ==∗ ∃ i, ⌜φ i⌝ ∗ (ownE {[i]} -∗ iWorld_car W_INV) ∗ ownI i P ∗ ownD {[i]}.
  Proof.
    iIntros (Hfresh) "Hw". rewrite /W_INV -lock /=. iDestruct "Hw" as (I) "[Hw HI]".
    iMod (ownD_alloc_strong (λ i, I !! i = None ∧ φ i)) as (i) "[%HIi HD]". {
      intros E. destruct (Hfresh (E ∪ dom I))
        as (i & [? HIi%not_elem_of_dom]%not_elem_of_union & ?); eauto. }
    destruct HIi as [HIi ?].
    iMod (own_update with "Hw") as "[Hw HiP]".
    { eapply (gmap_view_alloc _ i DfracDiscarded (to_agree _)); [|done..].
      by rewrite /= !lookup_fmap HIi. }
    iModIntro; iExists i;  iSplit; [done|]. rewrite /ownI; iFrame "HiP".
    iFrame "HD".
    iIntros "HE". iExists (<[i:=P]>I); iSplitL "Hw".
    { by rewrite !fmap_insert. }
    iApply (big_sepM_insert _ I); first done.
    iFrame "HI". by iRight.
  Qed.
End world.

Lemma InvEn_le `{!invES Σ} E1 E2 : E1 ⊆ E2 → InvEn E1 ⊑ InvEn E2.
Proof.
  intros H.
  replace E2 with (E1∪E2∖E1) by (symmetry; by apply union_difference_L).
  exists (W_INV_TKN (E2∖E1)).
  rewrite /InvEn W_INV_TKN_union; last set_solver.
  apply: assoc.
Qed.
Global Hint Resolve InvEn_le : world.

Section inv.
  Context `{!wupdGS Σ, !invES Σ}.
  Implicit Types i : positive.
  Implicit Types N : namespace.
  Implicit Types E : coPset.
  Implicit Types P Q R : iProp Σ.
  Implicit Types W : iWorld Σ.

  (** ** Internal model of invariants *)
  Definition own_inv (N : namespace) (P : iProp Σ) : iProp Σ :=
    ∃ i, ⌜i ∈ (↑N:coPset)⌝ ∧ ownI i P.

  Lemma own_inv_acc W `{!inW W W_INV} E N P :
    ↑N ⊆ E → own_inv N P =⟨W<+>W_INV_TKN E,W<+>W_INV_TKN (E∖↑N)⟩=∗
    ▷ P ∗ (▷ P =⟨W<+>W_INV_TKN (E∖↑N),W<+>W_INV_TKN E⟩=∗ True).
  Proof.
    iIntros (HN) "Hown".
    iApply (wupd_world_mono_l W_INV W); first apply: inW_le.
    iApply (wupd_mono _ _ (▷ P ∗
      (▷ P =⟨W_INV<+>W_INV_TKN (E ∖ ↑N),W_INV<+>W_INV_TKN E⟩=∗ True))%I). {
      apply bi.sep_mono_r, bi.wand_intro_r. rewrite bi.wand_elim_l.
      iApply wupd_world_mono_l. apply: inW_le.
    }

    rewrite wupd.wupd_unseal /wupd.wupd_def.
    iDestruct "Hown" as (i) "[Hi #HiP]".
    iDestruct "Hi" as % ?%elem_of_subseteq_singleton.
    rewrite !iWorld_sum_sep !/W_INV_TKN.
    rewrite {1 4}(union_difference_L (↑ N) E) // ownE_union; last set_solver.
    rewrite {1 5}(union_difference_L {[ i ]} (↑ N)) // ownE_union; last set_solver.
    iIntros "(Hw & [HE $] & $) !> !>".
    iDestruct (ownI_open i with "[$Hw $HE $HiP]") as "($ & $ & HD)".
    iIntros "HP [Hw $] !> !>". iApply (ownI_close _ P). by iFrame.
  Qed.

  Lemma fresh_inv_name (E : gset positive) N : ∃ i, (i ∉ E) ∧ i ∈ (↑N:coPset).
  Proof.
    exists (coPpick (↑ N ∖ gset_to_coPset E)).
    rewrite -elem_of_gset_to_coPset (comm and) -elem_of_difference.
    apply coPpick_elem_of.
    apply set_infinite_non_empty, difference_infinite, gset_to_coPset_finite.
    apply nclose_infinite.
  Qed.

  Lemma own_inv_alloc E N P : ▷ P =⟨InvEn E⟩=∗ own_inv N P.
  Proof.
    iIntros "HP".
    rewrite wupd.wupd_unseal /wupd.wupd_def.
    rewrite /InvEn iWorld_sum_sep.
    iIntros "[Hw $]".
    iMod (ownI_alloc (.∈ (↑N : coPset)) P with "[$HP $Hw]")
      as (i ?) "[$ ?]"; auto using fresh_inv_name.
    do 2 iModIntro. iExists i. auto.
  Qed.

  (* This does not imply [own_inv_alloc] due to the extra assumption [↑N ⊆ E]. *)
  Lemma own_inv_alloc_open N E P :
    ↑N ⊆ E → ⊢ |=⟨InvEn E,InvEn (E∖↑N)⟩=>
      own_inv N P ∗ (▷P =⟨InvEn (E∖↑N),InvEn E⟩=∗ True).
  Proof.
    intros Sub.
    rewrite wupd.wupd_unseal /wupd.wupd_def.
    rewrite !iWorld_sum_sep !/W_INV_TKN.
    iIntros "[Hw HE]".
    iMod (ownI_alloc_open (.∈ (↑N : coPset)) P with "Hw")
      as (i ?) "(Hw & #Hi & HD)"; auto using fresh_inv_name.
    iAssert (ownE {[i]} ∗ ownE (↑ N ∖ {[i]}) ∗ ownE (E ∖ ↑ N))%I
      with "[HE]" as "(HEi & HEN\i & HE\N)".
    { rewrite -?ownE_union; [|set_solver..].
      rewrite assoc_L -!union_difference_L //. set_solver. }
    do 2 iModIntro. iFrame "HE\N". iSplitL "Hw HEi"; first by iApply "Hw".
    iSplitL "Hi".
    { iExists i. auto. }
    iIntros "HP [Hw HE\N]".
    iDestruct (ownI_close with "[$Hw $Hi $HP $HD]") as "[$ HEi]".
    do 2 iModIntro.
    iCombine "HEi HEN\i HE\N" as "HEN".
    rewrite -?ownE_union; [|set_solver..].
    rewrite assoc_L -!union_difference_L //; set_solver.
  Qed.

  Lemma own_inv_to_inv M P: own_inv M P -∗ inv M P.
  Proof.
    iIntros "#I". rewrite inv_unseal. iIntros (E H).
    iPoseProof (own_inv_acc with "I") as "H"; eauto.
  Qed.

  (** ** Public API of invariants *)
  Global Instance inv_contractive N : Contractive (inv N).
  Proof. rewrite inv_unseal. solve_contractive. Qed.

  Global Instance inv_ne N : NonExpansive (inv N).
  Proof. apply: contractive_ne. Qed.

  Global Instance inv_proper N : Proper (equiv ==> equiv) (inv N).
  Proof. apply: ne_proper. Qed.

  Global Instance inv_persistent N P : Persistent (inv N P).
  Proof. rewrite inv_unseal. apply _. Qed.

  Lemma inv_alter N P Q : inv N P -∗ ▷ □ (P -∗ Q ∗ (Q -∗ P)) -∗ inv N Q.
  Proof.
    rewrite inv_unseal. iIntros "#HI #HPQ !>" (E H).
    iMod ("HI" $! E H) as "[HP Hclose]".
    iDestruct ("HPQ" with "HP") as "[$ HQP]".
    iIntros "!> HQ". iApply "Hclose". iApply "HQP". done.
  Qed.

  Lemma inv_iff N P Q : inv N P -∗ ▷ □ (P ↔ Q) -∗ inv N Q.
  Proof.
    iIntros "#HI #HPQ". iApply (inv_alter with "HI").
    iIntros "!> !> HP". iSplitL "HP".
    - by iApply "HPQ".
    - iIntros "HQ". by iApply "HPQ".
  Qed.

  Lemma inv_alloc E N P : ▷ P =⟨InvEn E⟩=∗ inv N P.
  Proof.
    iIntros "HP". iApply own_inv_to_inv.
    iApply (own_inv_alloc E N with "HP").
  Qed.

  Lemma inv_alloc_open N E P :
    ↑N ⊆ E → ⊢ |=⟨InvEn E,InvEn (E∖↑N)⟩=>
      inv N P ∗ (▷P =⟨InvEn (E ∖ ↑N),InvEn E⟩=∗ True).
  Proof.
    iIntros (?). iMod own_inv_alloc_open as "[HI $]"; first done.
    iApply own_inv_to_inv. done.
  Qed.

  Lemma inv_acc E N P :
    ↑N ⊆ E → inv N P =⟨InvEn E,InvEn (E∖↑N)⟩=∗
    ▷ P ∗ (▷ P =⟨InvEn (E ∖ ↑N),InvEn E⟩=∗ True).
  Proof.
    rewrite inv_unseal /inv_def; iIntros (?) "#HI".
    iApply (wupd_world_mono_l); first apply: inW_le.
    iMod ("HI" with "[//]") as "[$ Hclose]". iModIntro.
    iIntros "HP".
    iApply (wupd_world_mono_l); first apply: inW_le.
    by iRevert "HP".
  Qed.

  Lemma inv_combine N1 N2 N P Q :
    N1 ## N2 →
    ↑N1 ∪ ↑N2 ⊆@{coPset} ↑N →
    inv N1 P -∗ inv N2 Q -∗ inv N (P ∗ Q).
  Proof.
    rewrite inv_unseal. iIntros (??) "#HinvP #HinvQ !>"; iIntros (E ?).
    iMod ("HinvP" with "[%]") as "[$ HcloseP]"; first set_solver.
    iMod ("HinvQ" with "[%]") as "[$ HcloseQ]"; first set_solver.
    iApply wupd_world_intro.
    { apply iWorld_le_sum; first apply iWorld_le_refl.
      exists (W_INV_TKN ((E ∖ ↑N1 ∖ ↑N2)∖(E ∖ ↑N))).
      rewrite -W_INV_TKN_union; last set_solver.
      f_equiv. rewrite -union_difference_L; set_solver.
    }
    iIntros "Hclose [HP HQ]".
    iMod "Hclose" as % _. iMod ("HcloseQ" with "HQ") as % _. by iApply "HcloseP".
  Qed.

  Lemma inv_combine_dup_l N P Q :
    □ (P -∗ P ∗ P) -∗
    inv N P -∗ inv N Q -∗ inv N (P ∗ Q).
  Proof.
    rewrite inv_unseal. iIntros "#HPdup #HinvP #HinvQ !>" (E ?).
    iMod ("HinvP" with "[//]") as "[HP HcloseP]".
    iDestruct ("HPdup" with "HP") as "[$ HP]".
    iMod ("HcloseP" with "HP") as % _.
    iMod ("HinvQ" with "[//]") as "[$ HcloseQ]".
    iIntros "!> [HP HQ]". by iApply "HcloseQ".
  Qed.

  Lemma except_0_inv N P : ◇ inv N P ⊢ inv N P.
  Proof.
    rewrite inv_unseal /inv_def. iIntros "#H !>" (E ?).
    iMod "H". by iApply "H".
  Qed.

  (** ** Proof mode integration *)
  Global Instance is_except_0_inv N P : IsExcept0 (inv N P).
  Proof. apply except_0_inv. Qed.

  Global Instance into_inv_inv N P : IntoInv (inv N P) N := {}.

  Global Instance into_acc_inv N P E:
    IntoAcc (X := unit) (inv N P)
            (↑N ⊆ E) True
            (wupd (InvEn E) (InvEn (E ∖ ↑N)))
            (wupd (InvEn (E ∖ ↑N)) (InvEn E))
            (λ _ : (), (▷ P)%I) (λ _ : (), (▷ P)%I) (λ _ : (), None).
  Proof.
    rewrite /IntoAcc /accessor bi.exist_unit.
    iIntros (?) "#Hinv _". by iApply inv_acc.
  Qed.

  Global Instance into_acc_inv_both W1 W2 N P E:
    IntoAcc (X := unit) (inv N P)
            (↑N ⊆ E) True
            (wupd (W1<+>InvEn E<+>W2) (W1<+>InvEn (E ∖ ↑N)<+>W2))
            (wupd (W1<+>InvEn (E ∖ ↑N)<+>W2) (W1<+>InvEn E<+>W2))
            (λ _ : (), (▷ P)%I) (λ _ : (), (▷ P)%I) (λ _ : (), None).
  Proof.
    rewrite /IntoAcc /accessor bi.exist_unit.
    iIntros (?) "#Hinv _".
    iApply wupd_world_frame_l_discard. iApply wupd_world_frame_r_discard.
    iInv "Hinv" as "$" "Hclose". iIntros "!> HP".
    iApply wupd_world_frame_l_discard. iApply wupd_world_frame_r_discard.
    by iMod ("Hclose" with "HP").
  Qed.

  Global Instance into_acc_inv_left W1 N P E:
    IntoAcc (X := unit) (inv N P)
            (↑N ⊆ E) True
            (wupd (W1<+>InvEn E) (W1<+>InvEn (E ∖ ↑N)))
            (wupd (W1<+>InvEn (E ∖ ↑N)) (W1<+>InvEn E))
            (λ _ : (), (▷ P)%I) (λ _ : (), (▷ P)%I) (λ _ : (), None).
  Proof.
    rewrite /IntoAcc /accessor bi.exist_unit.
    iIntros (?) "#Hinv _".
    iApply wupd_world_frame_l_discard.
    iInv "Hinv" as "$" "Hclose". iIntros "!> HP".
    iApply wupd_world_frame_l_discard.
    by iMod ("Hclose" with "HP").
  Qed.

  Global Instance into_acc_inv_right W2 N P E:
    IntoAcc (X := unit) (inv N P)
            (↑N ⊆ E) True
            (wupd (InvEn E<+>W2) (InvEn (E ∖ ↑N)<+>W2))
            (wupd (InvEn (E ∖ ↑N)<+>W2) (InvEn E<+>W2))
            (λ _ : (), (▷ P)%I) (λ _ : (), (▷ P)%I) (λ _ : (), None).
  Proof.
    rewrite /IntoAcc /accessor bi.exist_unit.
    iIntros (?) "#Hinv _".
    iApply wupd_world_frame_r_discard.
    iInv "Hinv" as "$" "Hclose". iIntros "!> HP".
    iApply wupd_world_frame_r_discard.
    by iMod ("Hclose" with "HP").
  Qed.

  (** ** Derived properties *)
  Lemma inv_acc_strong E N P :
    ↑N ⊆ E → inv N P =⟨InvEn E,InvEn (E∖↑N)⟩=∗
    ▷ P ∗ ∀ E', ▷ P =⟨InvEn E', InvEn (↑N ∪ E')⟩=∗ True.
  Proof.
    iIntros (?) "Hinv".
    iPoseProof (inv_acc (↑ N) N with "Hinv") as "H"; first done.
    rewrite difference_diag_L.
    iPoseProof (wupd_world_frame_r_discard _ _ (W_INV_TKN (E ∖ ↑ N)) with "H") as "H".
    iEval (rewrite -!assoc) in "H".
    rewrite -!W_INV_TKN_union; [|set_solver..].
    rewrite left_id_L -union_difference_L //. iMod "H" as "[$ H]"; iModIntro.
    iIntros (E') "HP".
    iPoseProof (wupd_world_frame_r_discard _ _ (W_INV_TKN E') with "(H HP)") as "H".
    iEval (rewrite -!assoc -wupd_world_frame_r) in "H".
    iEval (rewrite -wupd_world_frame_r).
    rewrite !iWorld_sum_sep /W_INV_TKN /=.
    rewrite -{1}ownE_union; last set_solver.
    rewrite left_id_L.
    iIntros "HE'". iSpecialize ("H" with "HE'").
    iMod "H" as "[[HN HE'] $]". iModIntro.
    iPoseProof (ownE_disjoint with "HN HE'") as "%".
    rewrite ownE_union; last set_solver.
    iFrame.
  Qed.

  Lemma inv_acc_timeless E N P `{!Timeless P} :
    ↑N ⊆ E → inv N P =⟨InvEn E,InvEn (E∖↑N)⟩=∗
    P ∗ (P =⟨InvEn (E∖↑N),InvEn E⟩=∗ True).
  Proof.
    iIntros (?) "Hinv". iMod (inv_acc with "Hinv") as "[>HP Hclose]"; auto.
    iIntros "!> {$HP} HP". iApply "Hclose"; auto.
  Qed.

  Lemma inv_split_l N P Q : inv N (P ∗ Q) -∗ inv N P.
  Proof.
    iIntros "#HI". iApply inv_alter; eauto.
    iIntros "!> !> [$ $] $".
  Qed.
  Lemma inv_split_r N P Q : inv N (P ∗ Q) -∗ inv N Q.
  Proof.
    rewrite (comm _ P Q). eapply inv_split_l.
  Qed.
  Lemma inv_split N P Q : inv N (P ∗ Q) -∗ inv N P ∗ inv N Q.
  Proof.
    iIntros "#H".
    iPoseProof (inv_split_l with "H") as "$".
    iPoseProof (inv_split_r with "H") as "$".
  Qed.

End inv.

Lemma InvEn_alloc `{!wupdGS Σ, !invEpreS Σ}: ⊢ |==> ∃ _ : invES Σ, |=⟨⊥,InvEn ⊤⟩=> emp .
Proof.
  iStartProof.
  iMod (own_alloc (gmap_view_auth (DfracOwn 1) ∅)) as (γI) "HI";
    first by apply gmap_view_auth_valid.
  iMod (own_alloc (CoPset ⊤)) as (γE) "HE"; first done.
  iMod (own_alloc (GSet ∅)) as (γD) "HD"; first done.
  iModIntro.
  iExists {|invES_inG := _; invariant_name := γI;
    inv_enabled_name := γE; inv_disabled_name := γD|}.
  rewrite -(left_id ⊥ (<+>)%iworld (InvEn ⊤)).
  iApply wupd_world_frame_r_post.
  rewrite /InvEn iWorld_sum_sep /W_INV -lock /= /ownE.
  iFrame "HE".
  iExists ∅. rewrite fmap_empty big_opM_empty. by iFrame.
Qed.
