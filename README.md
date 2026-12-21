# Linear degrees

Every order automorphism of the binary linear degrees is the identity.
[Main](LinearDegrees/Main.lean) proves the unconditional theorem in Lean 4.37.0.

```lean
theorem Lin.rigidity (π : Lin.Degree ≃o Lin.Degree) : π = OrderIso.refl Lin.Degree
```

An oracle is a function from natural numbers to bits. Each output bit is
the parity of a computably supplied finite list of input bits plus a computable
constant bit. Repeated indices cancel in pairs. List lengths may grow without
bound. The degree order is the quotient by mutual reducibility.

## Proof guide

* [Basic](LinearDegrees/Basic.lean) and [Operations](LinearDegrees/Operations.lean)
  define computable lists of parity queries with a computable constant bit,
  prove composition with no fixed bound on list length, and construct the
  order, joins and countability of the reduction family.
* [Graph](LinearDegrees/Graph.lean) characterizes submodules that are graphs
  using the order, and proves the composition formula over any ring using
  the graph of the negative map. This standalone lemma also works in characteristic three.
  The main proof uses [Split](LinearDegrees/Split.lean) and
  [Frame](LinearDegrees/Frame.lean) to reason directly about degrees.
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

* [Test](LinearDegrees/Test.lean) realizes the order test directly with
  parity operators. [Variation](LinearDegrees/Variation.lean) varies one
  unseen position per column. [Candidates](LinearDegrees/Candidates.lean)
  proves `Lin.candidate_test` with countable sections everywhere and
  coverage of every representative of the correct degree on generic inputs.

* [Lusin](LinearDegrees/Lusin.lean) covers an analytic relation with countable
  sections by countably many Borel graphs, using simultaneous splitting
  and analytic separation. [Representation](LinearDegrees/Representation.lean)
  applies this to the candidate test. The resulting theorem `Lin.generic_lift`
  supplies the Borel representative on a comeager set for any automorphism.
* [Local](LinearDegrees/Local.lean) and [Difference](LinearDegrees/Difference.lean)
  extract a linear map L with deg(Lx) ≤ π(deg x) for every x.
  [Shift](LinearDegrees/Shift.lean) and [Rows](LinearDegrees/Rows.lean)
  control the shift recurrence outside finitely many exceptional columns.
* [Triangular](LinearDegrees/Triangular.lean) and [Decode](LinearDegrees/Decode.lean)
  compile a triangular system into computable lists recovering x from Lx
  when a fixed finite prefix of x vanishes. Zeroing this prefix preserves
  degree. Thus every degree a satisfies a ≤ π(a). Applying this to the inverse
  gives equality.

See [the ternary note](TERNARY.md) for an informal extension.

## Verification

```sh
lake exe cache get Mathlib.Computability.PartrecCode Mathlib.Order.RelIso.Basic \
  Mathlib.Topology.Baire.BaireMeasurable Mathlib.Topology.Baire.Lemmas \
  Mathlib.Topology.Baire.CompleteMetrizable Mathlib.Topology.MetricSpace.PiNat \
  Mathlib.MeasureTheory.Constructions.BorelSpace.Basic Mathlib.MeasureTheory.Constructions.Polish.Basic \
  Mathlib.LinearAlgebra.Span.Defs Mathlib.Tactic.Abel
lake build
lake env lean scripts/Audit.lean
```

The audit reports only `propext`, `Classical.choice` and `Quot.sound` for all 41 declarations it checks.

See [third_party](third_party/README.md) for adapted proof sources.
