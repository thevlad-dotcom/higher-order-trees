# higher-order-trees

Rocq development for the paper *Domain-Theoretic Interaction Trees for
Higher-Order Effects* (David Nowak and Vlad Rusu).

Everything in the paper is mechanized here: definitions, examples,
theorems and proofs. Nothing is admitted.

## Building

Requires Rocq 9.3 and its Stdlib 9.2.

    rocq makefile -f _CoqProject -o Makefile
    make

## Layout

- `lib/`: the domain-theory library of our earlier papers (DCPOs, CPOs,
  continuous functions, fixed points, monads, the extended reals).
- `ho/`: the present work. `ho/README.md` describes every file.

| Paper                                   | Main files in `ho/`                                    |
|-----------------------------------------|--------------------------------------------------------|
| Domain equations, canonicity            | `EP.v`, `Limit.v`, `LocalCont.v`, `Sys*.v`, `RuleFunctor.v` |
| Interaction trees, fold, monad, freeness | `NTree*.v`, `ITree.v`, `ITFold.v`, `ITMonad.v`, `Free.v` |
| Congruence, combination of effects      | `Cong.v`, `CondEq.v`, `ITCoprod.v`, `DomEqSum.v`       |
| Program logics                          | `DITWp.v`, `DITHoare.v`, `DITWhile.v`, `ObsChange.v`   |
| Examples                                | `HOStore*.v`, `HOSyracuse*.v`, `CallccK*.v`, `Retry.v` |

## Axioms

The proofs use five axioms of the Rocq standard library: excluded middle,
propositional and functional extensionality, proof irrelevance, and
constructive indefinite description. The results about costs and
probabilities also use the two axioms of Rocq's library of real numbers.

## Size

About 22,900 lines (`rocq wc`): 6,300 in `lib/`, 16,500 in `ho/`.
