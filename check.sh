#!/usr/bin/env bash
set -euo pipefail

if [[ $# -ne 1 ]]; then
  printf 'Usage: bash check.sh /path/to/formal-conjectures\n' >&2
  exit 2
fi

src=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/proofs" && pwd)
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT

cd -- "$1"
lake env bash -eu -c '
  src=$1
  build=$2
  export LEAN_PATH="$build:${LEAN_PATH:-}"
  for module in LocalDensity SplitOddDensity SphereReduction SalieSum OddSalieSum \
      SalieRootFactors GaussQuadPinned SalieJacobi SalieDiagonal InverseSumCompletion \
      PrimeAverageCauchy InverseSumCRT HalfWeightInverseSum HalfWeightDiagonal BilinearInversePhase \
      FactorPairReciprocity PrimeCorrelationCompletion TaylorKloosterman KloostermanCompletionBound \
      SmoothInverseWeight RamanujanMean CorrelationFrequencyGCD BilinearCorrelationBound \
      BilinearPrimeRows ReverseCorrelationPhase JacobiFourierCRT JacobiProgression \
      ShortSideProgressions ShortSideBilinearPhase CoprimeIntervalSum CoprimeInverseWeight \
      ReverseCorrelationBound ReverseFactorPair MiddleRangePower; do
    lean -j1 --root="$src" -o "$build/$module.olean" "$src/$module.lean"
  done
' check.sh "$src" "$build"
