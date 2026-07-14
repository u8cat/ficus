# Building Extensible Program Logics through Effect Handlers

## Building the development

The development is known to compile with

- [Rocq](https://rocq-prover.org/) 9.1.0
- [std++](https://gitlab.mpi-sws.org/iris/stdpp) 1.13.0
- [Iris](https://gitlab.mpi-sws.org/iris/iris/) 4.5.0
- [Autosubst](https://github.com/rocq-community/autosubst) dev

The recommended way to install the dependencies is through [opam](https://opam.ocaml.org/doc/Install.html).

1. Install [opam](https://opam.ocaml.org/doc/Install.html) if not already installed (a version greater than 2.0 is required).
2. Create a new switch and link it to the project.
```
opam switch create ficus 5.3.0
opam switch link ficus .
```
3. Add the Rocq and Iris `opam` repositories.
```
opam repo add rocq-released https://rocq-prover.org/opam/released
opam repo add iris-dev https://gitlab.mpi-sws.org/iris/opam.git
opam update
```
4. Install the right version of the dependencies as specified in the opam files.
```
opam install . --deps-only
```

5. Build the development.
```
eval $(opam env)
make
```

## Code structure

- The development of Ficus is at `theories/` directory, and the development of PureFicus is at `theories_pure/` directory. Both follow the same structure.
    + `language/*.v`: the definition of (Pure)FicusLang
    + `language/effects/*.v`: the protocols and client-site reasoning rules of effects
    + `language/effects/impl/`: the handlers of effects and their specifications
    + `language/worlds/`: the definition and reasoning rules of worlds
    + `language/lib/`: various library functions, for FicusLang, it includes a full port of the HeapLang standard library
    + `program_logic/`: the development of Ficus/PureFicus logic
      * `transformer.v`: the extensible protocol aligning algorithm based on typeclasses
      * `tactic.v`: the implementation of `ewp_apply` tactic.
    + `rel_logic/`: the development of ReFicus logic
    + `typing/`: definitions of several type systems
    + `client_languages/`: closed languages modeled by (Pure)Ficus
- Additional end-to-end results are at the `case_studies/` directory.
    + `yield.v`: the proof that `yield` refines `()` under `run_conc`, justifying the soundness of Ficus concurrency model
    + `prophheap.v`: the implicit prophecies technique discussed in §5.1
    + `durable_state.v`: a closed program using the durable pair mentioned in §5.2.3
    + `ironfleet.v`: the proof that `yield` refines `()` under `run_dist`, justifying the soundness of IronFleet-style distributed execution model
    + `hw_queue.v`: a port of the HeapLang's Herlihy-Wing queue example
    + `predet/`: the soundness proof of the pre-deterministic model used by PureFicus

## License

This Rocq development is free software: you can redistribute it and/or modify it under the terms of the GNU Lesser General Public License as published by the Free Software Foundation, either version 3 of the License, or (at your option) any later version.
