# Artifact Evaluation

This is a specific guideline for the artifact evaluation.

## List of claims

### Section 2

- Figure 1, the syntax of FicusLang: defined at `theories/language/syntax.v`, and additionally, the operational semantics is defined at `theories/language/semantics.v`.
- Figure 2, the `run_state` handler: `state_run` at `theories/language/effects/impl/state_run.v`.
- §2.2, protocol: defined as record `iEff` at `theories/program_logic/protocols.v`; the monotonicity requirement corresponds to the `iEff_mono` field of the record.
- Figure 3, reasoning rules about `ewp`: all rules are at `theories/program_logic/basic_reasoning_rules.v`.
    + Ewp-Value: `ewp_value`;
    + Ewp-Do: `ewp_do`;
    + Ewp-Mono: the combination of `ewp_wand` and `ewp_prot_mono`;
    + Ewp-Frame: `ewp_frame_l`;
    + Ewp-Step: `ewp_step`;
    + Ewp-Bind: `ewp_bind`.
- §2.2, the STATE protocol: `STATE` at `theories/language/effects/state.v`. Note that the definition of `READ` and `WRITE` uses syntactic sugar for the basic form of protocols, and the lemmas `READ_eq` and `WRITE_eq` use a form that matches the paper definition.
- Ewp-Read: `ewp_read` at `theories/language/effects/state.v`.
- Ewp-Write: `ewp_write` at `theories/language/effects/state.v`.
- Ewp-Try: `ewp_try_with` at `theories/program_logic/shallow_handler_reasoning.v`.
- Ewp-StateGo: `go_spec` at `theories/language/effects/impl/state_run.v`.
- Ewp-StateRun: `state_run_spec` at `theories/language/effects/impl/state_run.v`.
- “Building a Hierarchy of Effects” paragraph: definitions in this paragraph are at `theories/program_logic/protocols.v`.
    + `⊕` combinator: `iEff_sum`;
    + `⊑` preorder: `iEff_le`;
    + `tags(Ψ)`: typeclass `tagged_iEff`.
- §2.2, the HEAP protocol: `DROP_HEAP` at `theories/language/effects/heap.v`.
- Theorem 2.1: this is a special case of Theorem 5.1, so it doesn't have a direct Rocq correspondence. Theorem 5.1 corresponds to `ewp_adequacy` at `theories/program_logic/adequacy.v`.

### Section 3

- Figure 4, the `run_conc` handler: `conc_run` at `theories/language/effects/impl/conc_run.v`.
- §3.2, worlds: record `iWorld` at `theories/program_logic/wupd.v`.
    + `⊕` combinator: `iWorld_sum`;
    + `⊑` preorder on worlds: `iWorld_le`;
    + `⊥` world: `iWorld_bottom`.
- §3.2, world update modality `W1 |⇛W2 P`: `wupd` at `theories/program_logic/wupd.v`.
- Figure 5, reasoning rules for `wupd` and `ewp` with worlds: `wupd` rules are at `theories/program_logic/wupd.v` and `ewp` rules are at `theories/program_logic/basic_reasoning_rules.v`.
    + Wupd-Intro: `wupd_world_intro`;
    + Wupd-Elim: `wupd_elim`;
    + Wupd-Frame: `wupd_world_frame_r_discard`;
    + Ewp-ValueWupd: `ewp_value_wupd`;
    + Ewp-WupdPre: `wupd_ewp`;
    + Ewp-WupdPost: `ewp_wupd`;
    + Ewp-DoWupd: `ewp_do_wupd`;
    + Ewp-WorldFrame: `ewp_world_frame_r`.
- “Recovering Iris Invariants” paragraph: definitions in this paragraph are at `theories/language/worlds/invariants.v`.
    + TokI: `InvEn`;
    + the invariant assertion: `inv N P`;
    + Wupd-InvAcc: `inv_acc`.
- §3.3, the ATOM protocol transformer: `ATOM` at `theories/language/effects/atom.v`.
- §3.3, `eff-atomic(e)`: typeclass `EffectAtomic` at `theories/program_logic/effect_atomic.v`.
- Ewp-InvAcc: the combination of `lift_ewp` at `theories/program_logic/effect_atomic.v` and `inv_acc` at `theories/language/worlds/invariants.v`. In proofmode, the `iInv` tactic serves the functionality of this rule.
- §3.3, the CONC protocol: `CONC` at `theories/language/effects/conc.v`.
- Ewp-Fork: `ewp_fork` at `theories/language/effects/conc.v`.
- Ewp-ConcRun: the combination of `conc_run_spec` at `theories/language/effects/impl/conc_run.v` and `ATOM_elim` at `theories/language/effects/atom.v`.
- §3.3, the ATOMHEAP protocol: `ATOM_HEAP` at `theories/language/effects/atomheap.v`, plus the `FREE` protocol.
- §3.4, “In fact, an ewp under these protocols satisfies all reasoning rules that the HeapLang wp satisfies.”
    + Reasoning rules spread across multiple files:
        * `theories/program_logic/basic_reasoning_rules.v`,
        * `theories/language/effects/heap.v`,
        * `theories/language/effects/atomheap.v`,
        * `theories/language/effects/conc.v`,
        * `theories/language/effects/proph.v`,
        * `theories/language/effects/atomproph.v`, and
        * `theories/language/worlds/invariants.v`;
    + a closed program with all handlers installed is at `theories/client_languages/heaplang.v`.
- §3.4, tactics:
    + The `ewp_apply` and `ewp_pures` tactics are at `theories/program_logic/tactics.v`;
    + tactics for stepping over specific effects are at `theories/language/effects/*.v`, for example,
        * `ewp_alloc`, `ewp_load`, `ewp_store`, and `ewp_free` are at `theories/language/effects/heap.v`,
        * `ewp_cmpxchg`, `ewp_xchg`, and `ewp_faa` are at `theories/language/effects/atomheap.v`.
- §3.4, porting HeapLang proofs:
    + the HeapLang standard library: `theories/language/lib/`; most HeapLang files correspond to homonym files in Ficus, except that
        * `assert.v`, `diverge.v`, and `unwrap.v` are merged into `utility.v`,
        * `atomic_heap.v` is ignored because handlers and protocols already provide an alternative approach for a general logically atomic heap interface, and
        * `nondet_bool.v` is ignored because the `Pick` primitive already generates non-deterministic booleans;
    + the Herlihy-Wing queue: `case_studies/hw_queue.v`.

### Section 4

- Espec-Pure: `step_pure` at `theories/rel_logic/spec_gen.v`.
- Espec-Do: `step_prot'` at `theories/rel_logic/spec_gen.v`.
- §4.2, the espec rules for STATE: `spec_prot_read` and `spec_prot_write` at `theories/rel_logic/effects/spec_state.v`.
- §4.2, the rule for installing the `run_state` handler: `spec_prot_state_run` at `theories/rel_logic/effects/spec_state.v`.
- Theorem 4.1: `refines_adequate` at `theories/rel_logic/adequacy.v`.
- “Constructing the Effect Specification Resource” paragraph: all definitions here are at `theories/rel_logic/spec_gen.v`.
    + The generic `spec` predicate: typeclass `spec_gen`;
    + `genspec`: `spec_prot`;
    + `handler`: `spec_handler_ctx`;
    + the specialized `spec`: `spec` at `theories/rel_logic/spec_ra.v`.
- §4.3, `spec_t^γ(e)`: `spec_thread γ t e` at `theories/rel_logic/effects/spec_conc.v`.
- §4.3, `CTX^γ(W, Ψ)`: `W_CONC_CTX γ W Ψ` at `theories/rel_logic/effects/spec_conc.v`.
- §4.3, `espec^{γ;t}_W e ⟨Ψ⟩`: `spec_thread_prot γ t e W Ψ` at `theories/rel_logic/effects/spec_conc.v`.
- §4.3, the CONCₛ protocol: `SPEC_CONC` at `theories/rel_logic/effects/spec_conc.v`.
- Spec-Fork: `spec_thread_prot_fork` at `theories/rel_logic/effects/spec_conc.v`.
- Spec-ConcRun: `spec_prot_conc_run` at `theories/rel_logic/effects/spec_conc.v`.
- §4.4, `e₁ ≲ctx^H e₂ : τ`: `ctx_refines` at `theories/typing/system_f_ref_conc/contextual_refinement.v`.
- §4.4, `⟦τ⟧^E(e₁,e₂)`: `refines_def` at `theories/rel_logic/model_conc.v`.
- Theorem 4.2: `fundamental` at `theories/typing/system_f_ref_conc/fundamental.v`.
- §4.4, `H_CONC`: `close_off` at `theories/typing/system_f_ref_conc/soundness.v`.
- Theorem 4.3: `refines_sound` at `theories/typing/system_f_ref_conc/soundness.v`.
- “Contextual Equivalence of Preemption” paragraph: all definitions and theorems are at `case_studies/yield.v`.
    + `yield`: `yield`;
    + the two directions of the logical refinement: `refines_yield_unit` and `refines_unit_yield`;
    + `yield ≃ctx^{H_CONC} () : unit`: `ctx_equiv_yield_unit`;
    + `e1; yield; e2 ≃ctx^{H_CONC} e1; e2 : τ`: `ctx_equiv_yield_seq`.

### Section 5

- `primProph(v)`: `primitive_proph` at `theories/program_logic/state_reasoning.v`.
- Ewp-Obs: `ewp_observe` at `theories/program_logic/state_reasoning.v`.
- Theorem 5.1: `ewp_adequacy` at `theories/program_logic/adequacy.v`.
- “Encoding Local Prophecy Variables” paragraph:
    + NEWPROPH/RESOLVE_PROPH protocol: `NEWPROPH`/`RESOLVE_PROPH` at `theories/language/effects/proph.v`;
    + `filter`: `proph_filter` at `theories/language/effects/impl/proph_impl.v`;
    + `proph(p, v)`: `proph` at `theories/language/effects/proph.v`;
    + the invariant `I`: `prophmap_inv` at `theories/language/effects/impl/proph_impl.v`, which additionally keeps the counter for fresh prophecy identifiers (`state γ #next`) that the paper omits;
    + the `run_proph` handler: `proph_run` at `theories/language/effects/impl/proph_run.v`.
- “Atomic Prophecies” paragraph:
    + RESOLVE protocol: `RESOLVE` at `theories/language/effects/atomproph.v`;
    + the `run_atomproph` handler: `atomproph_run` at `theories/language/effects/impl/atomproph_run.v`.
- “Implicit Prophecies” paragraph: `case_studies/prophheap.v`.
    + The handler `prophheap_run` re-raises each heap operation and then records the results of loads, stores, and CAS with the primitive `Observe` of §5, instead of raising a `resolve` effect.

### Section 6

- Figure 7, the `run_crash_trigger` handler: `crash_trigger_run` at `theories/language/effects/impl/crash_trigger_run.v`.
- Figure 7, the `run_crash` handler: `crash_recover_run` at `theories/language/effects/impl/crash_recover_run.v`, with specification `crash_recover_run_spec`.
- Footnote 6, the combination of `run_crash_trigger` and `run_conc`: `crashconc_run` at `theories/language/effects/impl/crashconc_run.v`.
- §6.1, `CC(R)`: `CBrwEn ⊤ R` at `theories/language/worlds/crash_borrows.v`. The Rocq version has an extra parameter for temporarily opening crash borrows (like invariants).
- §6.1, the DURA protocol transformer: `DURA` at `theories/language/effects/dura.v`.
- §6.1, the post-crash modality `♦`: `postcrash` at `theories/language/effects/crash.v`.
- §6.1, the required specification for the top level main procedure: a premise of `disklang_adequacy` at `theories/client_languages/disklang.v`, which uses CRASHCONC instead of DURA because the closed program runs under `crashconc_run`.
- §6.1, the CRASHCONC protocol: `CRASHCONC` at `theories/language/effects/crashconc.v`.
- §6.1, the FORK' protocol: `FORK (W<+>CBrwEn ⊤ emp)`, which is equivalent to the paper definition by `CRASHFORK_eq` at `theories/language/effects/crashconc.v`.
- “Concurrency with Crashes” paragraph: all definitions and theorems are at `theories/language/worlds/crash_borrows.v`.
    + the crash borrow: `cbrw N P R` (the Rocq version contains an extra namespace parameter for temporarily opening crash borrows);
    + Wupd-CBrwAlloc: `cbrw_alloc_r`;
    + Wupd-CBrwReturn: `cbrw_cancel`.
- Figure 8, the asynchronous disk protocol: `ADISK`, `ADiskLoad`, `ADiskStore`, and `ADiskBarrier` at `theories/language/effects/adisk.v`.
- §6.2, the prophetic disk points-to assertion `ℓ ↦d [vc] v`: `adisk_pointsto` at `theories/language/effects/adisk.v`.
- §6.2, rule `ℓ ↦d [vc] v ⊢ ♦ ℓ ↦d [vc] vc`: the combination of `adisk_elim` and `adisk_intro` at `theories/language/effects/adisk.v`.
    + Rocq splits `♦` on prophetic points-to into two modalities of the asynchronous disk handler: `adisk_elim` gives the synchronous disk points-to `l d↦ vc` under the crash modality `ad♦ ♦`, and after the restart, `adisk_intro` turns it back into `l ad↦[vc] vc` under the start modality `ad♢`.
- §6.2, rule `proph(p, v) ⊢ ♦(v = ε)`: `postcrash_proph` at `theories/language/effects/crash.v`.
- §6.3, `H_PERENNIAL(d)`: the handler context in `ctx_refines` at `theories/typing/system_f_adisk/contextual_refinement.v`.
- §6.3, `∀d. yield ≃ctx^{H_PERENNIAL(d)} () : unit`: `ctx_equiv_yield_unit` at `case_studies/adisk_yield.v`.
- Figure 9, the durable pair: `case_studies/simple_durable_pair.v`.
    + `read_pair` and `write_pair`: `read_durable_pair` and `write_durable_pair`;
    + `pair(a0, a1)`: `durable_pair_adisk a0 a1`;
    + `♦ pair(a0, a1)`: `ad♦ ♦ durable_pair_disk a0 a1`, stated with synchronous disk points-to (see §6.2 above);
    + `pair ⊢ ♦ pair`: `durable_pair_crash`;
    + Ewp-ReadPair: `read_durable_pair_spec`;
    + Ewp-WritePair: `write_durable_pair_spec`.
- §6.4, the thread-safe durable pair: `theories/language/lib/durable_pair.v`. A closed program using the durable pair is at `case_studies/durable_state.v`.

### Section 7

- The NETWORK protocol: `NET` at `theories/language/effects/net.v`.
- The network points-to assertion `t ⇝ M`: `net_pointsto` at `theories/language/effects/net.v`.
- The `run_network` handler: `net_run` at `theories/language/effects/impl/net_run.v`.
- The DISTR protocol: `DISTR` at `theories/language/effects/distr.v`.
- The `run_distr` handler: `distr_run` at `theories/language/effects/impl/distr_run.v`.
- The proof that `yield ≃ctx ()` under the distributed execution model: `ctx_equiv_yield_unit` at `case_studies/ironfleet.v`.
- The node-local specification resource `specn^γ_t(e)`: `spec_node` at `theories/rel_logic/effects/spec_distr.v`.

### Appendix A

- PureFicusLang: the syntax is at `theories_pure/language/syntax.v` and the operational semantics is at `theories_pure/language/semantics.v`.
- §A.1, the PICK protocol and `pick`: `PICK` and `Pick` at `theories_pure/language/effects/nondet.v`.
- §A.1, the `run_pick` handler: `nondet_run` at `theories_pure/language/effects/impl/nondet_run.v`.
- Ewp-PickRun: `nondet_run_spec` at `theories_pure/language/effects/impl/nondet_run.v`.
- §A.2, the OBSERVE protocol and `observe`: `OBSERVE` and `Observe` at `theories_pure/language/effects/primproph.v`.
- §A.2, the `run_observe` handler: `primproph_run` at `theories_pure/language/effects/impl/primproph_run.v`, with specification `primproph_run_spec`.
- §A.2, the additional ghost state of PureFicus:
    + snapshots: `snapshot` at `theories_pure/program_logic/snapshot.v`;
    + permissions on labels: `labelEn` at `theories_pure/program_logic/snapshot.v`;
    + time receipts: `TR` at `theories_pure/program_logic/timereceipt.v`;
    + tracking the surrounding evaluation context: `ewp_ectx_def` at `theories_pure/program_logic/weakest_precondition.v`, whose reasoning rules are at `theories_pure/program_logic/ectx_rules.v`.
- Theorem A.1: `ewp_adequacy` at `theories_pure/program_logic/adequacy.v`.
- §A.3, the handlers `run'_pick` and `run'_observe` in FicusLang: `nondet_run` at `theories/language/effects/impl/nondet_run.v` and `primproph_run` at `theories/language/effects/impl/primproph_run.v`, with specifications `nondet_run_spec` and `primproph_run_spec`.
- §A.3, `H_p` and `H_f`: `Hctx_P` and `Hctx_F` at `case_studies/predet/defs.v`.
- §A.3, `≪e≫`: `translate` at `case_studies/predet/defs.v`.
- Theorem A.2: `model_soundness` at `case_studies/predet/model_soundness.v`.

## Download, installation, and sanity-testing

To download the artifact from GitHub, run
```sh
git clone https://github.com/u8cat/ficus.git
cd ficus
```

Optionally, you may switch to the specific version accompanying the paper.
```sh
git checkout popl2027-aec-final
```

To download the artifact from Zenodo, click the download button on the webpage or run
```sh
wget https://zenodo.org/records/24397939/files/ficus.tar.xz
tar xf ficus.tar.xz
cd ficus
```

For installation, please first follow the “Building the development” section of [README.md](../README.md) to build.

After building, you may optionally install the development to the `ficus` opam switch, but this step is not necessary for artifact evaluation.
```sh
dune install rocq-ficus
dune install rocq-pureficus
```

Since this is a proof artifact, a successful build means all theorems are valid, and no extra testing is needed.

Additionally, you can search for the word `admit` to ensure every theorem is indeed proved.
```sh
grep -i admit -R case_studies/ theories/ theories_pure/; echo $?
```
This should output `1`, indicating no occurrence is found.

## Evaluation instructions

The first thing to do is to carefully compare the definitions and theorem statements on paper with their corresponding Rocq code. For this step, we recommend viewing the code interactively in an IDE, for example

- [VsRocq](https://github.com/rocq-prover/vsrocq) for VS Code,
- [Proof General](https://proofgeneral.github.io/) for Emacs, and
- [Coqtail](https://github.com/whonore/Coqtail) for Vim.

You may also use the standalone RocqIDE if you don't use any editors above.

Use the `Print Assumptions` command if you want to inspect what axioms a theorem depends on. For example, appending this to the end of `case_studies/yield.v` prints what axioms `ctx_equiv_yield_seq` depends on:
```rocq
Print Assumptions ctx_equiv_yield_seq.
```
The output should be
```
Axioms:
FunctionalExtensionality.functional_extensionality_dep :
  ∀ (A : Type) (B : A → Type) (f g : ∀ x : A, B x),
    (∀ x : A, f x = g x) → f = g
```

This command is typically slow because Rocq traverses the whole proof term recursively to search for axioms and the result is not cached.

If you decide to verify other client code or add a new effect, the best way is to use existing files as a template.

- For client code verification, `theories/language/lib/spin_lock.v` is a good example for non-atomic specifications and `logatom_lock.v` is an example for logically atomic specifications. For a non-atomic specification in the form of a Texan triple, the typical first line of the proof is `iIntros (Ψ Φ ?%activate) "HPre HΦ".` Here, `activate` is necessary to make the protocol lifting algorithm work.
- For new effects, the HEAP effect is a good example:
    + The protocol is defined at `theories/language/effects/heap.v`;
    + the implementation of individual operations is at `theories/language/effects/impl/heap_impl.v`;
    + the effect handler is at `theories/language/effects/impl/heap_run.v`.

## Additional artifact description

Please refer to [README.md](../README.md) on file structure and how to use Ficus as a dependency.
