all: build
.PHONY: all

build:
	@dune build --profile dev --display=short
.PHONY: build

build-ci:
	@dune build --profile ci --display=short --build-dir=_build_ci
.PHONY: build-ci

clean:
	@dune clean
	@dune clean --build-dir=_build_ci
	@# Make sure not to enter the `_opam` folder.
	find [a-z]*/ \( -name "*.d" -o -name "*.vo" -o -name "*.vo[sk]" -o -name "*.aux" -o -name "*.cache" -o -name "*.glob" -o -name "*.vio" \) -print -delete || true
	rm -f Makefile.coq .lia.cache
.PHONY: clean
