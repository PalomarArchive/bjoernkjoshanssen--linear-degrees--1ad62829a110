# Linear degrees

Lean 4.37.0 formalization in progress of the proposed rigidity proof for
binary linear degrees. **The unconditional rigidity theorem is still open in this development.**

* [Basic](LinearDegrees/Basic.lean) and [Operations](LinearDegrees/Operations.lean)
  define computable lists of parity queries with a computable constant bit,
  prove composition with no fixed bound on list length, and construct the
  order, joins and countability of the reduction family.
* [Graph](LinearDegrees/Graph.lean) characterizes submodules that are graphs
  using the order, and proves the composition formula over any ring using
  the graph of the negative map. This part works in characteristic three.
* [Inseparable](LinearDegrees/Inseparable.lean) uses bounded diagonal
  evaluation to construct the marker and the computable affine operators.
  [Readings](LinearDegrees/Readings.lean) proves self-coding and countability
  of readings modulo computable errors. The separate column errors need
  no uniform enumeration.
* [BorelGenericList](LinearDegrees/BorelGenericList.lean) through
  [BorelRigidity](LinearDegrees/BorelRigidity.lean) prove that a countable
  Borel candidate cover correct on a comeager set yields a Borel function
  representing the automorphism on a comeager set. The five arguments
  used to recover a generic list are handled by open maps.

Remaining work includes connecting the graph test to the concrete degrees,
the disjointness construction and countable-section argument producing
the cover, and the local linearization and shift decoding proof.

## Verification

```sh
lake exe cache get Mathlib.Computability.PartrecCode Mathlib.Order.RelIso.Basic \
  Mathlib.Topology.Baire.BaireMeasurable Mathlib.Topology.Baire.Lemmas \
  Mathlib.Topology.Baire.CompleteMetrizable Mathlib.Topology.MetricSpace.PiNat \
  Mathlib.MeasureTheory.Constructions.BorelSpace.Basic Mathlib.LinearAlgebra.Span.Defs Mathlib.Tactic.Abel
lake build
lake env lean scripts/Audit.lean
```

See [third_party](third_party/README.md) for adapted proof sources.
