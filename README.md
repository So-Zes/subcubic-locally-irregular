# Locally irregular edge-colouring of subcubic graphs

Every finite decomposable simple graph of maximum degree at most three admits a locally irregular edge-colouring with at most three colours. A colouring is locally irregular when, on each edge, the two ends have different degrees in the colour of that edge. *Decomposable* means that such a colouring exists with some finite palette.

The theorem below is machine-checked in Lean. No mathematician has refereed the proof or its exposition. The paper gives the construction, its finite tables and a correspondence between the lemmas and the source files. [Read the paper](paper/paper.md) · [PDF](paper/paper.pdf)

```lean
namespace SubcubicLocallyIrregular

open Classical

theorem exists_three_coloring {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hdeg : G.maxDegree ≤ 3) (hG : IsDecomposable G) :
    ∃ c : G.edgeSet → Fin 3, IsLocallyIrregularEdgeColoring G c
```

## Build and check

From the repository root with Lean installed through Elan, fetch the pinned Mathlib cache, build the library and check both formulations against explicit neighbour counts.

```sh
lake exe cache get
lake build --wfail
lake env lean -DwarningAsError=true tests/Statements.lean
```

The check verifies that both formulations and the public theorem depend on exactly `propext`, `Classical.choice` and `Quot.sound`, then prints the fully qualified names. For an independent kernel replay of all library declarations, run the following after the build. Allow more than 5 GB of memory.

```sh
lake env lean --run Check.lean
```

## Repository

- The public definitions and theorem use arbitrary finite vertex types. [Statement.lean](SubcubicLocallyIrregular/Statement.lean) · [Main.lean](SubcubicLocallyIrregular/Main.lean)
- The proof on numbered vertices runs from palette reduction through the cactus decomposition, port tables and reconstruction. [FinStatement.lean](SubcubicLocallyIrregular/FinStatement.lean) · [FinTheorem.lean](SubcubicLocallyIrregular/FinTheorem.lean) · [Library](SubcubicLocallyIrregular/)
- Four Python generators reproduce the Lean data. Run the commands below to compare each file byte-for-byte and to test the construction independently on small and random graphs. They use the Python 3.10+ standard library. [Scripts](scripts/) · [Certificates](SubcubicLocallyIrregular/Certificates/)

```sh
python3 scripts/arm_certificates.py
python3 scripts/branch_caps.py
python3 scripts/cycle_one_leaf.py
python3 scripts/packed_arm_data.py
python3 scripts/check_construction.py
```

## Provenance and related work

OpenAI's GPT-6.2 Astra running in Codex found the proof and its Lean formalization from the statement in Lean and a short list of known techniques, without internet access. At the maintainer's request, the runs were set up and supervised with Anthropic's Claude. Codex also wrote the paper, whose prose is outside the Lean kernel's guarantee.

Baudon, Bensmail, Hocquard, Senhaji and Sopena proved a five-colour bound for decomposable subcubic graphs, and Lužar, Przybyło and Soták improved it to four. The three-colour assertion is Conjecture 6.1 of the arXiv version of the paper by Lužar, Maceková, Rindošová, Soták, Sroková and Štorgel. Public issue 888, opened by aadrianvv on 26 November 2026, reports independent partial results, including the subcubic case without a K₄ minor and all subdivisions of simple bipartite cubic graphs. It leaves the general case open. We found no earlier proof of the full statement in searches of arXiv, OpenAlex, Crossref, HAL, Zenodo and GitHub on 3 December 2026. [Five-colour bound](https://doi.org/10.7494/opmath.2018.38.6.795) · [Four-colour bound](https://doi.org/10.1007/s10878-018-0313-7) · [Conjecture 6.1](https://arxiv.org/abs/2210.04649) · [Independent work](https://github.com/1337isnot1337/solved-conjectures/issues/888)

## Licence

Licensed under the Apache License, Version 2.0. [LICENSE](LICENSE)
