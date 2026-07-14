(* tactics.v *)

(* In this file, we define simple tactics for manipulating a weakest
   precondition. In particular, we wish to automate two kinds of reasoning:
   the application of the bind rule and the application of the step rule.

   Because in this project we study more than one notion of weakest
   precondition, we try to achieve modularity with respect to the underlying
   definition of this notion. Therefore, we parameterize the core tactics with
   the lemma that proves either the bind rule or the step rule for the
   corresponding notion of weakest precondition.
*)

From stdpp Require Import hlist.
From iris.proofmode Require Import base string_ident classes spec_patterns coq_tactics reduction environments.
From iris.proofmode Require Export ltac_tactics.
From ficus.language Require Import peff_lang.
From ficus.program_logic Require Export weakest_precondition basic_reasoning_rules effect_atomic.

From Ltac2 Require Ltac2.

(* ========================================================================== *)
(** Tactics. *)

Lemma tac_wp_expr_eval `{!mirisGS peff_lang Σ} Δ W1 W2 Ψ Φ e e' :
  (∀ (e'':=e'), e = e'') →
  envs_entails Δ (EWP e' @ W1,W2 <|Ψ|> {{ Φ }}) →
  envs_entails Δ (EWP e  @ W1,W2 <|Ψ|> {{ Φ }}).
Proof. by intros ->. Qed.

Tactic Notation "ewp_expr_eval" tactic3(t) :=
  iStartProof;
  lazymatch goal with
  | |- envs_entails _ (ewp_def ?W1 ?W2 ?e ?Ψ1 ?ϕ) =>
    notypeclasses refine (tac_wp_expr_eval _ _ _ _ _ e _ _ _);
      [let x := fresh in intros x; t; unfold x; notypeclasses refine eq_refl|]
  | _ => fail "ewp_expr_eval: not a 'ewp'"
  end.
Ltac ewp_expr_simpl := ewp_expr_eval simpl.

(* -------------------------------------------------------------------------- *)

(* Tactics [reshape_expr_*] reshapes [e] to [fill e' K] such that [tac K e'] succeeds.
   When there exist multiple possible reshaping, [reshape_expr_least] chooses the smallest
   [e'] and [reshape_expr_greatest] chooses the largest [e']. *)
Ltac reshape_expr_least e tac :=
  (* Context constructed by [add_item] has *smaller* context item in the front,
     while the context used by [fill] has *larger* context item in the front.
     For compatability with [fill], the tactic reverses the context before calling [tac].*)
  let reverse_ctx k :=
    let rec go acc k :=
      match k with
      | []       => acc
      | ?f :: ?k => go (f :: acc) k
      end
    in
    go ([] : ectx) k
  in
  let rec go k e :=
    match e with
    | Do ?e                 => add_item DoCtx k e
    | App ?e (Val ?v)       => add_item (AppLCtx v) k e
    | App ?e1 ?e2           => add_item (AppRCtx e1) k e2
    | UnOp ?op ?e           => add_item (UnOpCtx op) k e
    | BinOp ?op ?e (Val ?v) => add_item (BinOpLCtx op v) k e
    | BinOp ?op ?e1 ?e2     => add_item (BinOpRCtx op e1) k e2
    | If ?e0 ?e1 ?e2        => add_item (IfCtx e1 e2) k e0
    | Pair ?e (Val ?v)      => add_item (PairLCtx v) k e
    | Pair ?e1 ?e2          => add_item (PairRCtx e1) k e2
    | Fst ?e                => add_item FstCtx k e
    | Snd ?e                => add_item SndCtx k e
    | InjL ?e               => add_item InjLCtx k e
    | InjR ?e               => add_item InjRCtx k e
    | Case ?e0 ?e1 ?e2      => add_item (CaseCtx e1 e2) k e0
    | Observe ?e            => add_item ObserveCtx k e

    | _                     => let k := reverse_ctx k in tac k e
  end
  with add_item f k e := go (f :: k) e || (let k := reverse_ctx k in tac k e)
  in go ([] : ectx) e.

Ltac reshape_expr_greatest e tac :=
  let reverse_ctx k :=
    let rec go acc k :=
      match k with
      | []       => acc
      | ?f :: ?k => go (f :: acc) k
      end
    in
    go ([] : ectx) k
  in
  let rec go k e :=
    match e with
    | _                     => let k := reverse_ctx k in tac k e

    | Do ?e                 => add_item DoCtx k e
    | App ?e (Val ?v)       => add_item (AppLCtx v) k e
    | App ?e1 ?e2           => add_item (AppRCtx e1) k e2
    | UnOp ?op ?e           => add_item (UnOpCtx op) k e
    | BinOp ?op ?e (Val ?v) => add_item (BinOpLCtx op v) k e
    | BinOp ?op ?e1 ?e2     => add_item (BinOpRCtx op e1) k e2
    | If ?e0 ?e1 ?e2        => add_item (IfCtx e1 e2) k e0
    | Pair ?e (Val ?v)      => add_item (PairLCtx v) k e
    | Pair ?e1 ?e2          => add_item (PairRCtx e1) k e2
    | Fst ?e                => add_item FstCtx k e
    | Snd ?e                => add_item SndCtx k e
    | InjL ?e               => add_item InjLCtx k e
    | InjR ?e               => add_item InjRCtx k e
    | Case ?e0 ?e1 ?e2      => add_item (CaseCtx e1 e2) k e0
    | Observe ?e            => add_item ObserveCtx k e
  end
  with add_item f k e := go (f :: k) e
  in go ([] : ectx) e.

(** [EWP]-Specific Tactics. *)

(* This class is switch on whether [ewp_pure_core] unfolds function definitions. *)
Class EwpPureCore_Rec := { }.
Class EwpPureCore_Do := { }.

Ltac ewp_pure_core lemma e :=
  lazymatch e with
  (* | Val _ =>
     idtac *)
  | Do (Val _) =>
      lazymatch goal with
      | H: EwpPureCore_Do |- _ =>
        lemma; [apply pure_prim_step_Do|]
      end
  | TryWith (Val _) _ _ =>
     lemma; [apply pure_prim_step_TryWithVal|]
  | Rec _ _ _ =>
     lemma; [apply pure_prim_step_Rec|]
  | App (Val (RecV _ _ _)) (Val _) =>
     lemma; [apply pure_prim_step_beta|]
  | App (Val (ContV _)) (Val _) =>
     lemma; [apply pure_prim_step_Cont|]
  | App (Val ?v1) (Val ?v2) =>
    lazymatch goal with
    | H: EwpPureCore_Rec |- _ =>
      let Heq := fresh in
      assert (v1 = v1) as Heq by reflexivity;
      rewrite {2}/v1 in Heq;
      rewrite Heq; lemma; [apply pure_prim_step_beta|]; rewrite -!Heq;
      clear Heq
    end
  | UnOp _ _ =>
     lemma; [apply pure_prim_step_UnOp; first try reflexivity|]
  | BinOp _ _ _ =>
     lemma; [apply pure_prim_step_BinOp; first try reflexivity|]
  | If (Val (LitV (LitBool _))) _ _ =>
     lemma; [apply pure_prim_step_If|]
  | Pair (Val _) (Val _) =>
     lemma; [apply pure_prim_step_Pair|]
  | Fst (Val (PairV _ _)) =>
     lemma; [apply pure_prim_step_Fst|]
  | Snd (Val (PairV _ _)) =>
     lemma; [apply pure_prim_step_Snd|]
  | InjL (Val _) =>
     lemma; [apply pure_prim_step_InjL|]
  | InjR (Val _) =>
     lemma; [apply pure_prim_step_InjR|]
  | Case (Val (InjLV _)) _ _ =>
     lemma; [apply pure_prim_step_Case_InjL|]
  | Case (Val (InjRV _)) _ _ =>
     lemma; [apply pure_prim_step_Case_InjR|]
  end.

Lemma tac_ewp_bind `{!mirisGS peff_lang Σ} K W2 `{!NeutralEctx K} Δ W1 W3 Ψ Φ e f :
  f = (λ e, fill K e) → (* as an eta expanded hypothesis so that we can `simpl` it *)
  envs_entails Δ (EWP e @ W1, W2 <|Ψ|> {{ v, EWP f (Val v) @ W2,W3 <|Ψ|> {{ Φ }} }})%I →
  envs_entails Δ (EWP fill K e @ W1, W3 <|Ψ|> {{ Φ }}).
Proof. rewrite envs_entails_unseal=> -> ->. by apply: (ewp_bind K W2). Qed.

Lemma tac_ewp_bind_nil `{!mirisGS peff_lang Σ} W2 Δ W1 W3 Ψ Φ e :
  envs_entails Δ (EWP e @ W1, W2 <|Ψ|> {{ v, |=⟨W2,W3⟩=>  Φ v }})%I →
  envs_entails Δ (EWP e @ W1, W3 <|Ψ|> {{ Φ }}).
Proof. rewrite envs_entails_unseal=> ->. apply (ewp_wupd W2). Qed.

Ltac ewp_bind_core k W force :=
  let apply_bind_rule k W force :=
    lazymatch eval hnf in k with
    | [] =>
      lazymatch force with
      | true =>
        lazymatch goal with
        | |- envs_entails _ (ewp_def ?W1 ?W2 _ _ _) => first
          [ unify W2 W
          | apply (tac_ewp_bind_nil W)]
        end
      | false => idtac
      end
    | _  => eapply (tac_ewp_bind k W);
      lazymatch goal with
      | |- _ = (λ e, fill _ e) => simpl; reflexivity
      | |- envs_entails _ _ => reduction.pm_prettify
      end
    end
  in

  apply_bind_rule k W force.

Tactic Notation "ewp_bind" open_constr(efoc) :=
  iStartProof;
  lazymatch goal with
  | |- envs_entails _ (ewp_def ?W1 ?W2 ?e ?Ψ1 ?ϕ) =>
    first [ reshape_expr_least e ltac:(fun K e' =>
      lazymatch e' with
      | Val _ => fail "ewp_bind: cannot bind to value" (* don't bind value *)
      | _ => unify e' efoc; ewp_bind_core K W1 false
      end)
          | fail 1 "ewp_bind: cannot find" efoc "in" e ]
  | _ => fail "ewp_bind: not a 'ewp'"
  end.

Tactic Notation "ewp_bind" open_constr(efoc) "with" uconstr(W3) :=
  iStartProof;
  lazymatch goal with
  | |- envs_entails _ (ewp_def ?W1 ?W2 ?e ?Ψ1 ?ϕ) =>
    first [ reshape_expr_least e ltac:(fun K e' =>
      lazymatch e' with
      | Val _ => fail "ewp_bind: cannot bind to value" (* don't bind value *)
      | _ => unify e' efoc; ewp_bind_core K W3 true
      end)
          | fail 1 "ewp_bind: cannot find" efoc "in" e ]
  | _ => fail "ewp_bind: not a 'ewp'"
  end.

(* The complementary version of [ewp_bind] that finds the greatest expression matching [efoc]. *)
Tactic Notation "ewp_cobind" open_constr(efoc) :=
  iStartProof;
  lazymatch goal with
  | |- envs_entails _ (ewp_def ?W1 ?W2 ?e ?Ψ1 ?ϕ) =>
    first [ reshape_expr_greatest e ltac:(fun K e' =>
      lazymatch e' with
      | Val _ => fail "ewp_cobind: cannot bind to value" (* don't bind value *)
      | _ => unify e' efoc; ewp_bind_core K W1 false
      end)
          | fail 1 "ewp_cobind: cannot find" efoc "in" e ]
  | _ => fail "ewp_cobind: not a 'ewp'"
  end.

Tactic Notation "ewp_cobind" open_constr(efoc) "with" uconstr(W3) :=
  iStartProof;
  lazymatch goal with
  | |- envs_entails _ (ewp_def ?W1 ?W2 ?e ?Ψ1 ?ϕ) =>
    first [ reshape_expr_greatest e ltac:(fun K e' =>
      lazymatch e' with
      | Val _ => fail "ewp_cobind: cannot bind to value" (* don't bind value *)
      | _ => unify e' efoc; ewp_bind_core K W3 true
      end)
          | fail 1 "ewp_cobind: cannot find" efoc "in" e ]
  | _ => fail "ewp_cobind: not a 'ewp'"
  end.

Tactic Notation "ewp_value" :=
  iApply ewp_value_wupd; lazymatch goal with
  | |- envs_entails _ (wupd ?W ?W ((ewp_def ?W1 ?W2 ?e ?Ψ1 ?ϕ))) =>
      iModIntro
  | |- envs_entails _ (wupd ?W ?W (wupd ?W _ _)) =>
      iModIntro
  | |- envs_entails _ (wupd _ ?W (wupd ?W ?W _)) =>
      iEval (rewrite wupd_idemp_r)
  | _ => idtac
  end.

Tactic Notation "ewp_pure" open_constr(efoc) :=
  iStartProof;
  lazymatch goal with
  | |- envs_entails _ (ewp_def ?W1 ?W2 ?e ?Ψ1 ?ϕ) =>
    first [ unify e efoc; ewp_value |
    unify e efoc; progress ewp_expr_simpl |
    reshape_expr_greatest e ltac:(
      fun K e' => unify e' efoc;
        ewp_bind_core K W1 false;
        ewp_pure_core ltac:(iApply ewp_pure_step') e';
        try iNext;
        try ewp_value;
        try ewp_expr_simpl
      )
          | fail 1 "ewp_pure: cannot find" efoc "in" e ]
  | _ => fail "ewp_pure: not a 'ewp'"
  end.

Tactic Notation "ewp_pure" := ewp_pure _.

Tactic Notation "ewp_pure" open_constr(efoc) "credit:" constr(Hcred) :=
  iStartProof;
  lazymatch goal with
  | |- envs_entails _ (ewp_def ?W1 ?W2 ?e ?Ψ1 ?ϕ) =>
    first [ unify e efoc; progress ewp_expr_simpl |
      reshape_expr_greatest e ltac:(
      fun K e' => unify e' efoc;
        ewp_bind_core K W1 false;
        ewp_pure_core ltac:(iApply ewp_pure_step_lc') e';
        try iNext; iIntros Hcred;
        try ewp_value;
        try ewp_expr_simpl
      )
          | fail 1 "ewp_pure: cannot find" efoc "in" e ]
  | _ => fail "ewp_pure: not a 'ewp'"
  end.

Tactic Notation "ewp_pure" "credit:" constr(Hcred) := ewp_pure _ credit: Hcred.

Tactic Notation "ewp_rec" :=
  let H := fresh in
  assert (H: EwpPureCore_Rec) by constructor;
  ewp_pure (App _ _);
  clear H.
Tactic Notation "ewp_lam" := ewp_rec.

Tactic Notation "ewp_pures" := repeat ewp_pure.

Tactic Notation "ewp_pures" "credit:" constr(Hcred) :=
  ewp_pure credit: Hcred;
  repeat (ewp_pure credit: "f41ce13b279e215d"; iCombine Hcred "f41ce13b279e215d" as Hcred).

Module EwpApplyImpl.
  Import Ltac2 Printf.

  (* We have to copy the definition from ltac_tactics.v because there is no way to use a locate
  tactic. But inconsistently, iSpecializePat_go is not local. *)
  Local Ltac iSpecializeArgs_go H xs :=
  lazymatch xs with
  | hnil => idtac
  | hcons ?x ?xs =>
     notypeclasses refine (tac_forall_specialize _ H _ _ _ _ _ _ _);
       [pm_reflexivity ||
        let H := pretty_ident H in
        fail "iSpecialize:" H "not found"
       |tc_solve ||
        let P := match goal with |- IntoForall ?P _ => P end in
        fail "iSpecialize: cannot instantiate" P "with" x
       |lazymatch goal with (* Force [A] in [ex_intro] to deal with coercions. *)
        | |- ∃ _ : ?A, _ =>
          notypeclasses refine (@ex_intro A _ x _)
        end; [shelve..|pm_reduce; iSpecializeArgs_go H xs]]
  end.

  (* constr's can only be accessed with there is only one goal in focus, so use
    wrap to access constr's (TODO: this statement is based on my experience, and
    I don't how Rocq document describes this behavior) *)
  Ltac2 Notation "wrap" f(thunk(tactic)) :=
    Control.focus 1 1 (f).

  (* use Ltac2 to backtrack on multiple goals *)
  Ltac2 applyH (lem : constr) (tac_suc : Ltac1.t) : unit :=
    let rec type_goal (name : constr) (type : constr) : constr * constr :=
      let n := Control.numgoals () in
      Control.focus n n (fun () =>
      lazy_match! type with
      | ewp_def _ _ ?e' ?ψ _ => (e',ψ)
      | bi_wand _ (ewp_def _ _ ?e' ?ψ _) => (e',ψ)
      | bi_wand _ ?t2 =>
        ltac1:(name tac_suc|- iSpecializePat_go name [SGoal (SpecGoal GSpatial false [] [] false)]; first tac_suc ()) (Ltac1.of_constr name) tac_suc;
        type_goal name t2
      | bi_forall (λ (x: ?t1), @?t2 x) =>
        let v := '(_ : $t1) in
        let t2 := eval lazy beta in ($t2 $v) in
        ltac1:(name v|- iSpecializeArgs_go name (hcons v hnil)) (Ltac1.of_constr name) (Ltac1.of_constr v);
        type_goal name t2
      | ?t => Control.throw (Tactic_failure (Some (fprintf "ewp_apply: the tail of %t is not an 'ewp', tail = %t" lem t)))
      end) in

    let rec contains_effLe (t : constr) : bool :=
      lazy_match! t with
      | TCEffLe _ _ => true
      | TCAnd ?t1 ?t2 => Bool.or (contains_effLe t1) (contains_effLe t2)
      | _ => false
      end in

    lazy_match! goal with
    | [|- envs_entails _ (@ewp_def ?Σ _ ?w1 ?_w2 ?e ?ψ ?_ϕ)] =>
      (* The name and type of the hypothesis generated by [iPoseProofCore] *)
      let h_name := '(_ : ident) in
      let h_type := '(_ : iProp $Σ) in
      ltac1:(lem H_name H_type |- iPoseProofCore lem as false ltac:(fun H =>
        lazymatch iTypeOf H with Some (_, ?t) => unify H_name H; unify H_type t end))
        (Ltac1.of_constr lem) (Ltac1.of_constr h_name) (Ltac1.of_constr h_type);
      (* Protocol of lem.
        ψ_lem_lhs is the protocol in premise (typically on the LHS a TCEffLe),
        ψ_lem_rhs is the protocol in the tail EWP (typically on the RHS a TCEffLe)
        ψ_lem_lhs is the actual protocol required by lem, and ψ_lem_rhs is placeholder
        for the goal lem applies to. *)
      let (e',ψ_lem_rhs) := type_goal h_name h_type in
      let k := wrap ('(_ : ectx)) in
      wrap (ltac1:(e k e' |- reshape_expr_greatest e ltac:(fun k_ e'_ =>
        unify e' e'_; unify k k_))
        (Ltac1.of_constr e) (Ltac1.of_constr k) (Ltac1.of_constr e'));
      let n := Control.numgoals () in
      Control.once_plus (fun () =>
        (* apply lem directly *)
        Control.focus n n (fun () =>
          ltac1:(K w1 tac_suc h_name |-ewp_bind_core K w1 false; iApplyHyp h_name; tac_suc ())
            (Ltac1.of_constr k) (Ltac1.of_constr w1) tac_suc (Ltac1.of_constr h_name));
        Control.enter (fun () =>
          lazy_match! goal with
          | [|-?t] => if contains_effLe t then ltac1:(tc_solve) else ()
          end)) (fun _ =>
        (* lift the protocol*)
        let ψ_lem_lhs := wrap ('(_ : iEff $Σ)) in
        let rec unify_effLe (t : constr) : unit :=
          lazy_match! t with
          | TCEffLe ?ψ1 ?ψ2 =>
            if Constr.equal ψ2 ψ_lem_rhs then
              Std.unify ψ1 ψ_lem_lhs
            else
              (* unification failure could happen when some parameters are already in
              a more concrete form due to [ewp_apply xxx with "H"] *)
              try (Std.unify ψ1 ψ2)
          | TCAnd ?t1 ?t2 => unify_effLe t1; unify_effLe t2
          | _ => ()
          end in
        Control.enter (fun () =>
          lazy_match! goal with
          | [|-?t] => unify_effLe t
          end);
        Control.focus n n (fun () =>
          let hatom := Fresh.fresh (Fresh.Free.of_goal ()) (Option.get (Ident.of_string "Hatom")) in
          eassert ($hatom: EffectAtomic $e' _ _) by apply _;
          let hlift := Fresh.fresh (Fresh.Free.of_goal ()) (Option.get (Ident.of_string "Hlift")) in
          assert ($hlift: LiftProtocol $ψ $ψ_lem_lhs _ _ _) by apply _;
          let w_end := lazy_match! Constr.type (Control.hyp hlift) with
            LiftProtocol _ _ ?w_end _ _ =>w_end end in
          lazy_match! w_end with
          | Some ?w =>
            ltac1:(K w tac_suc h_name ψ_lem ψ w1 e' hatom hlift |-ewp_bind_core K w true;
              iApply (@lift_ewp' _ _ ψ_lem ψ w1 (Some w) _ _ e' _ _ w _ hatom hlift);
              [reflexivity|iApplyHyp h_name; tac_suc ();simpl compose])
              (Ltac1.of_constr k) (Ltac1.of_constr w) tac_suc (Ltac1.of_constr h_name)
              (Ltac1.of_constr ψ_lem_lhs) (Ltac1.of_constr ψ)
              (Ltac1.of_constr w1) (Ltac1.of_constr e') (Ltac1.of_ident hatom) (Ltac1.of_ident hlift)
          | None =>
            ltac1:(K tac_suc h_name ψ_lem ψ w1 e' hatom hlift |-ewp_bind_core K w1 false;
              iApply (@lift_ewp' _ _ ψ_lem ψ w1 None _ _ e' _ _ w1 _ hatom hlift);
              [trivial|iApplyHyp h_name; tac_suc ();simpl compose])
              (Ltac1.of_constr k) tac_suc (Ltac1.of_constr h_name)
              (Ltac1.of_constr ψ_lem_lhs) (Ltac1.of_constr ψ)
              (Ltac1.of_constr w1) (Ltac1.of_constr e') (Ltac1.of_ident hatom) (Ltac1.of_ident hlift)
          end;
          clear $hatom $hlift);
        Control.enter (fun () =>
          lazy_match! goal with
          | [|-?t] => if contains_effLe t then ltac1:(tc_solve) else ()
          end));
      Control.enter (fun () => ltac1:(try tc_solve))

    | [|- _] => Control.throw (Tactic_failure (Some (Message.of_string "ewp_apply: not an 'ewp'")))
    end.

End EwpApplyImpl.

Ltac ewp_apply_core_impl lem tac_suc :=
  let t := ltac2:(lem tac_suc |-
    EwpApplyImpl.applyH (Option.get (Ltac1.to_constr lem)) tac_suc) in
  t lem tac_suc.

Ltac ewp_apply_core lem tac_suc tac_fail := first
  [ewp_apply_core_impl lem tac_suc
  |tac_fail ltac:(fun _ => ewp_apply_core lem tac_suc tac_fail)
  |let P := type of lem in
    fail "ewp_apply: cannot apply" lem "in" P ].

Tactic Notation "ewp_apply" open_constr(lem) :=
  ewp_apply_core lem ltac:(fun _ => try iNext; try iModIntro (|=⟨_⟩=> _)%I (* ; ewp_expr_simpl *))
                     ltac:(fun cont => fail).
Tactic Notation "ewp_smart_apply" open_constr(lem) :=
  ewp_apply_core lem ltac:(fun _ => try iNext; try iModIntro (|=⟨_⟩=> _)%I (* ; ewp_expr_simpl *))
                     ltac:(fun cont => ewp_pure; []; cont ()).

Tactic Notation "ewp_apply" open_constr(lem) "as" constr(pat) :=
  ewp_apply lem; last iIntros pat.
Tactic Notation "ewp_apply" open_constr(lem) "as" "(" simple_intropattern(x1) ")"
    constr(pat) :=
  ewp_apply lem; last iIntros ( x1 ) pat.
Tactic Notation "ewp_apply" open_constr(lem) "as" "(" simple_intropattern(x1)
    simple_intropattern(x2) ")" constr(pat) :=
  ewp_apply lem; last iIntros ( x1 x2 ) pat.
Tactic Notation "ewp_apply" open_constr(lem) "as" "(" simple_intropattern(x1)
    simple_intropattern(x2) simple_intropattern(x3) ")" constr(pat) :=
  ewp_apply lem; last iIntros ( x1 x2 x3 ) pat.
Tactic Notation "ewp_apply" open_constr(lem) "as" "(" simple_intropattern(x1)
    simple_intropattern(x2) simple_intropattern(x3) simple_intropattern(x4) ")"
    constr(pat) :=
  ewp_apply lem; last iIntros ( x1 x2 x3 x4 ) pat.
Tactic Notation "ewp_apply" open_constr(lem) "as" "(" simple_intropattern(x1)
    simple_intropattern(x2) simple_intropattern(x3) simple_intropattern(x4)
    simple_intropattern(x5) ")" constr(pat) :=
  ewp_apply lem; last iIntros ( x1 x2 x3 x4 x5 ) pat.
Tactic Notation "ewp_apply" open_constr(lem) "as" "(" simple_intropattern(x1)
    simple_intropattern(x2) simple_intropattern(x3) simple_intropattern(x4)
    simple_intropattern(x5) simple_intropattern(x6) ")" constr(pat) :=
  ewp_apply lem; last iIntros ( x1 x2 x3 x4 x5 x6 ) pat.
Tactic Notation "ewp_apply" open_constr(lem) "as" "(" simple_intropattern(x1)
    simple_intropattern(x2) simple_intropattern(x3) simple_intropattern(x4)
    simple_intropattern(x5) simple_intropattern(x6) simple_intropattern(x7) ")"
    constr(pat) :=
  ewp_apply lem; last iIntros ( x1 x2 x3 x4 x5 x6 x7 ) pat.
Tactic Notation "ewp_apply" open_constr(lem) "as" "(" simple_intropattern(x1)
    simple_intropattern(x2) simple_intropattern(x3) simple_intropattern(x4)
    simple_intropattern(x5) simple_intropattern(x6) simple_intropattern(x7)
    simple_intropattern(x8) ")" constr(pat) :=
  ewp_apply lem; last iIntros ( x1 x2 x3 x4 x5 x6 x7 x8 ) pat.
Tactic Notation "ewp_apply" open_constr(lem) "as" "(" simple_intropattern(x1)
    simple_intropattern(x2) simple_intropattern(x3) simple_intropattern(x4)
    simple_intropattern(x5) simple_intropattern(x6) simple_intropattern(x7)
    simple_intropattern(x8) simple_intropattern(x9) ")" constr(pat) :=
  ewp_apply lem; last iIntros ( x1 x2 x3 x4 x5 x6 x7 x8 x9 ) pat.
Tactic Notation "ewp_apply" open_constr(lem) "as" "(" simple_intropattern(x1)
    simple_intropattern(x2) simple_intropattern(x3) simple_intropattern(x4)
    simple_intropattern(x5) simple_intropattern(x6) simple_intropattern(x7)
    simple_intropattern(x8) simple_intropattern(x9) simple_intropattern(x10) ")"
    constr(pat) :=
  ewp_apply lem; last iIntros ( x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 ) pat.

Tactic Notation "ewp_smart_apply" open_constr(lem) "as" constr(pat) :=
  ewp_smart_apply lem; last iIntros pat.
Tactic Notation "ewp_smart_apply" open_constr(lem) "as" "(" simple_intropattern(x1) ")"
    constr(pat) :=
  ewp_smart_apply lem; last iIntros ( x1 ) pat.
Tactic Notation "ewp_smart_apply" open_constr(lem) "as" "(" simple_intropattern(x1)
    simple_intropattern(x2) ")" constr(pat) :=
  ewp_smart_apply lem; last iIntros ( x1 x2 ) pat.
Tactic Notation "ewp_smart_apply" open_constr(lem) "as" "(" simple_intropattern(x1)
    simple_intropattern(x2) simple_intropattern(x3) ")" constr(pat) :=
  ewp_smart_apply lem; last iIntros ( x1 x2 x3 ) pat.
Tactic Notation "ewp_smart_apply" open_constr(lem) "as" "(" simple_intropattern(x1)
    simple_intropattern(x2) simple_intropattern(x3) simple_intropattern(x4) ")"
    constr(pat) :=
  ewp_smart_apply lem; last iIntros ( x1 x2 x3 x4 ) pat.
Tactic Notation "ewp_smart_apply" open_constr(lem) "as" "(" simple_intropattern(x1)
    simple_intropattern(x2) simple_intropattern(x3) simple_intropattern(x4)
    simple_intropattern(x5) ")" constr(pat) :=
  ewp_smart_apply lem; last iIntros ( x1 x2 x3 x4 x5 ) pat.
Tactic Notation "ewp_smart_apply" open_constr(lem) "as" "(" simple_intropattern(x1)
    simple_intropattern(x2) simple_intropattern(x3) simple_intropattern(x4)
    simple_intropattern(x5) simple_intropattern(x6) ")" constr(pat) :=
  ewp_smart_apply lem; last iIntros ( x1 x2 x3 x4 x5 x6 ) pat.
Tactic Notation "ewp_smart_apply" open_constr(lem) "as" "(" simple_intropattern(x1)
    simple_intropattern(x2) simple_intropattern(x3) simple_intropattern(x4)
    simple_intropattern(x5) simple_intropattern(x6) simple_intropattern(x7) ")"
    constr(pat) :=
  ewp_smart_apply lem; last iIntros ( x1 x2 x3 x4 x5 x6 x7 ) pat.
Tactic Notation "ewp_smart_apply" open_constr(lem) "as" "(" simple_intropattern(x1)
    simple_intropattern(x2) simple_intropattern(x3) simple_intropattern(x4)
    simple_intropattern(x5) simple_intropattern(x6) simple_intropattern(x7)
    simple_intropattern(x8) ")" constr(pat) :=
  ewp_smart_apply lem; last iIntros ( x1 x2 x3 x4 x5 x6 x7 x8 ) pat.
Tactic Notation "ewp_smart_apply" open_constr(lem) "as" "(" simple_intropattern(x1)
    simple_intropattern(x2) simple_intropattern(x3) simple_intropattern(x4)
    simple_intropattern(x5) simple_intropattern(x6) simple_intropattern(x7)
    simple_intropattern(x8) simple_intropattern(x9) ")" constr(pat) :=
  ewp_smart_apply lem; last iIntros ( x1 x2 x3 x4 x5 x6 x7 x8 x9 ) pat.
Tactic Notation "ewp_smart_apply" open_constr(lem) "as" "(" simple_intropattern(x1)
    simple_intropattern(x2) simple_intropattern(x3) simple_intropattern(x4)
    simple_intropattern(x5) simple_intropattern(x6) simple_intropattern(x7)
    simple_intropattern(x8) simple_intropattern(x9) simple_intropattern(x10) ")"
    constr(pat) :=
  ewp_smart_apply lem; last iIntros ( x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 ) pat.

(* Solve EffectAtomic *)
Ltac solve_effect_atomic_core e0 n0 :=
  lazymatch goal with
  | |- effect_atomic_def (Eff ?eff []) ?eff 0 =>
    apply effect_atom_effect
  | |- effect_atomic_def (Eff ?eff []) ?eff ?n =>
    let n_expect := eval cbv in (n0 - n) in
    fail "solve_effect_atomic: too many steps, please change the goal to 'EffectAtomic" e0 eff n_expect "'"
  | |- effect_atomic_def (Eff ?eff []) _ _ =>
    fail "solve_effect_atomic: mismatched eff, please change the goal to 'EffectAtomic" e0 eff n0 "'"
    | |- effect_atomic_def (Eff ?v _) _ _ =>
    fail "solve_effect_atomic: ¬EffectAtomic"
  | |- effect_atomic_def ?e ?eff (S ?n) =>
    let H1 := fresh in
    let H2 := fresh in
    assert (H1: EwpPureCore_Rec) by constructor;
    assert (H2: EwpPureCore_Do) by constructor;
    (reshape_expr_greatest e ltac:(fun k e' =>
      change e with (fill k e');
      ewp_pure_core ltac:(
        eapply effect_atom_step;
        first apply (pure_prim_step_fill k)) e')
      || fail "solve_effect_atomic: " e " is not reducible");
    clear H1 H2;
    simpl subst'; simpl fill;
    solve_effect_atomic_core e0 n0
  | |- effect_atomic_def _ ?eff 0 =>
    let n_expect := eval cbv in (match n0 with 0 => 1 | _ => n0*2 end) in
    fail "solve_effect_atomic: too few steps, try changing the goal to 'EffectAtomic" e0 eff n_expect "'"
  end.

Tactic Notation "solve_effect_atomic" :=
  lazymatch goal with
  | |- EffectAtomic ?e ?eff ?n => rewrite /EffectAtomic; solve_effect_atomic_core e n
  | _ => fail "solve_effect_atomic: not an 'EffectAtomic'"
  end.

Global Hint Extern 2 (envs_entails _ (|=⟨?x⟩=> _)) => iModIntro : core.

(* Solve x ≠ T, given  x ∉ {[T,...]} *)
Ltac solve_tag_neq :=
  solve [lazymatch goal with
  | Htagfresh: ?tag ∈ _ |- #(LitInt ?tag) ≠ #(LitInt _) =>
    let H := fresh "H" in
    intros H; inversion H; subst; contradict Htagfresh; compute_done
  | Htagfresh: ?tag ∈ _ |- ?tag ≠ _ =>
    let H := fresh "H" in
    intros H; subst; contradict Htagfresh; compute_done
  | Htagfresh: ?tag ∉ _ |- #(LitInt ?tag) ≠ #(LitInt _) =>
    let H := fresh "H" in
    intros H; inversion H; subst; contradict Htagfresh; compute_done
  | Htagfresh: ?tag ∉ _ |- ?tag ≠ _ =>
    let H := fresh "H" in
    intros H; subst; contradict Htagfresh; compute_done
  end].

(* Execute if xx = a then else if xx = b then ...  *)
Tactic Notation "ewp_switch" "using" tactic1(ne_solver) "," tactic1(eq_solver):=
  repeat (ewp_pures; (
    (rewrite {1}[in (EWP if bool_decide _ then _ else _ @ _,_ <|_|> {{_ }})%I]bool_decide_eq_false_2; [|ne_solver]) ||
    (rewrite {1}[in (EWP if bool_decide _ then _ else _ @ _,_ <|_|> {{_ }})%I]bool_decide_eq_true_2; [|eq_solver])));
  ewp_pures.

Tactic Notation "ewp_switch" "using" tactic1(ne_solver) := ewp_switch using ne_solver, done.
Tactic Notation "ewp_switch" := ewp_switch using done.

(* -------------------------------------------------------------------------- *)
(** Tests. *)

From iris.program_logic Require Import weakestpre.

Section tests.
  Context `{!mirisGS peff_lang Σ}.

  Goal ∀ Ψ, ⊢
    EWP
      (λ: <>, λ: <>, if: (#true && #false) then #() #() else #())%E #true #()
    <| Ψ |>{{ y, ⌜ y = #() ⌝ ∗ £ 6 }}.
  Proof. iIntros (?). ewp_pures credit: "H". by iFrame. Qed.

  Local Definition f_test := (λ: <>, #1)%V.
  Goal ∀ Ψ, ⊢
    EWP f_test #() <| Ψ |> {{ y, ⌜ y = #1 ⌝ }}.
  Proof. iIntros (?). Fail ewp_pure. by ewp_lam. Qed.

  Goal EffectAtomic ((λ: "x", do: (#0,"x")) #1) (#0, #1) 4.
  Proof. solve_effect_atomic. Qed.

  Goal EffectAtomic ((λ: "x" "y", do: (#0,("x","y"))) #1 #2) (#0, (#1, #2)) 7.
  Proof. solve_effect_atomic. Qed.

  Goal EffectAtomic ((λ: "x" "y" "z", do: (#0,("x","y","z"))) #1 #2 #3) (#0, (#1, #2, #3)) 10.
  Proof. solve_effect_atomic. Qed.
End tests.
