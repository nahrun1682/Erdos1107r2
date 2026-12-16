# Erdős Problem #1107 — r = 2

Lean formalization of the theorem that every sufficiently large natural number is a sum of at most three 2-powerful numbers. The target is `Erdos1107.erdos_1107.variants.two`. [Left to Solve target](https://lefttosolve.com/p/Erdos1107.erdos_1107.variants.two)

## Verified Lean checkpoints

| Lean modules | Verified result |
| --- | --- |
| `LocalDensity`, `SplitOddDensity` | Lower bounds for finite local representation densities at 2 and 5 for the fixed forms. |
| `SphereReduction` | A reduction of the two fixed-form cases to three squares with one coordinate divisible by 25. |
| `SalieSum`, `OddSalieSum`, `SalieJacobi`, `SalieRootFactors`, `GaussQuadPinned`, `SalieDiagonal` | Exact diagonal Salié formula for every odd modulus coprime to the diagonal argument, with the sum indexed by ordered coprime factor pairs. |
| `InverseSumCompletion` | A logarithmic loss for finite Fourier completion of interval inverse sums given a bound for the complete nonzero frequencies. |
| `PrimeAverageCauchy` | A Cauchy–Schwarz bound for the prime average on a rectangle in terms of its equal-prime and distinct-prime correlations and their one-variable slice bounds. |
| `InverseSumCRT`, `HalfWeightInverseSum` | The coprime factorization of a half-integral-weight Kloosterman sum into its odd-modulus Salié factor and its factor at the modulus divisible by four. |
| `HalfWeightDiagonal`, `BilinearInversePhase`, `FactorPairReciprocity`, `PrimeCorrelationCompletion` | An exact expansion of the diagonal sum over coprime factor pairs, a reciprocity identity that isolates an inverse phase, and logarithmic Fourier completion for correlations between two dilations. |
| `KloostermanCompletionBound`, `SmoothInverseWeight` | A concrete $q^{3/4}$ bound with a gcd factor and a logarithmic loss for incomplete correlations after subtracting the complete mean, and partial summation for the smooth inverse weight. |
| `RamanujanMean`, `BilinearCorrelationBound` | The exact Möbius formula for the complete mean and an explicit incomplete correlation bound including that mean and the reciprocal weight. |
| `CorrelationFrequencyGCD`, `BilinearPrimeRows`, `ReverseCorrelationPhase` | The gcd bound and full interval estimate for the first completion, and the common-modulus frequency identity for the second. |
| `JacobiFourierCRT`, `JacobiProgression` | Square-root Fourier bounds and vanishing mean for Jacobi symbols at odd squarefree moduli, and the resulting logarithmic bound for incomplete sums in coprime progressions. |
| `ShortSideProgressions`, `ShortSideBilinearPhase` | The short-side estimate for the factor-pair phase, with the inverse phase and reciprocal weight included, and an explicit $n^{3/4}$ upper bound for the dyadic contribution under the short-side cutoffs. |
| `ReverseFactorPair`, `ReverseCorrelationBound` | The exact phase and weighted interval correlation for completion in the second variable. |
| `CoprimeIntervalSum`, `CoprimeInverseWeight`, `MiddleRangePower` | Removal of coprimality restrictions with exact rescaled endpoints, and sufficient scale inequalities for a power saving in the prime average. |
| `HalfWeightDiagonal` | A bound of $\tau(q)\sqrt r$ for the normalized diagonal sum at modulus $qr$, used for the large-residual-factor tail. |

Formalization of the target theorem is in progress. The fixed-form route still needs a lower bound for the genus main term and a power saving for the error in the representation count. The official Left to Solve checker has yet to accept the target. [Moroz's fixed-form proof](https://www.numdam.org/book-part/AST_1992__209__275_0/) · [Iwaniec's coefficient estimate](https://doi.org/10.1007/BF01389423) · [Blomer's ternary estimates](https://www.impan.pl/shop/en/publication/transaction/download/product/83021)

## Reproduce the checks

Use Formal Conjectures at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with its dependencies built or cached. It uses Lean `v4.33.1` and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Run the following from this repository in Linux or WSL. [Pinned Formal Conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)

```sh
bash check.sh /path/to/formal-conjectures
```

The script compiles the modules in dependency order and prints the axiom dependencies of the highlighted declarations.

## Attribution

`proofs/GaussQuadPinned.lean` adapts Gauss's sign theorem from Peter W. Murphy under the [Apache 2.0 license](licenses/GaussQuadPinned-LICENSE). [Pinned upstream proof](https://github.com/DrMurphyIsIn/real-dirichlet-dbn-lean/blob/41672de34fc7c4aab157ec5f0b5962c18e29227e/lean/gauss/GaussQuad.lean)

`proofs/TaylorKloosterman.lean` adapts the all-modulus Kloosterman bound from `batchatco/omega27-lean` under the [Apache 2.0 license](licenses/TaylorKloosterman-LICENSE). [Pinned upstream proof](https://github.com/batchatco/omega27-lean/blob/fe694c79d25061596ea3983e8c3f3710e2e6bdc9/lean/KloostermanFourthMoment.lean)
