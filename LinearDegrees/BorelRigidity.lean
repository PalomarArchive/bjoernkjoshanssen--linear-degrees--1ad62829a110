module
/- Modified from btt-degrees for linear reducibility. See third_party. -/
/- Adapted for linear reductions from tt-auto, RequestProject/TT/Rigidity.lean.
   Apache-2.0. See third_party/tt-auto for license and attribution. -/

public import LinearDegrees.BorelCompareRows

/-!
# Borel representation of linear automorphisms

Every order automorphism has a Borel representative. The proof first obtains
a countable cover by candidates using masked arrays, then detects correct
candidates by a Borel test on sections of the comparison relation.
-/

public section

open Filter Topology

namespace LinRep
open Lin

/-- A candidate has the right degree exactly when its comparison test
succeeds on a nonmeager set of lists in V. -/
theorem comparison_iff {F : Rows → Rows} {j : ℕ} {V : Set Rows}
    (ho : IsOpen V) (hne : V.Nonempty) {X Z : Oracle}
    (h : ∀ᶠ u in residual Rows, u ∈ V → compares F j X u Z) (Y : Oracle) :
    deg Y = deg Z ↔ ¬ ∀ᶠ u in residual Rows, u ∈ V → ¬ compares F j X u Y := by
  constructor
  · intro he hn
    obtain ⟨u, hu, h₁, h₂⟩ := hit (h.and hn) ho hne
    apply h₂ hu
    unfold compares
    rw [he]
    exact h₁ hu
  · intro hn
    by_contra he
    apply hn
    filter_upwards [h] with u hu hv hy
    exact he (Meet.unique hy (hu hv))

theorem measurable_correct {π : Degree ≃o Degree} {g : Family} (h : Covers π g)
    {f : Oracle → Oracle} (hf : Measurable f) :
    MeasurableSet {X | deg (f X) = π (deg X)} := by
  choose p hp using fun X => deg_surjective (π (deg X))
  obtain ⟨F, hF, j, V, ho, hne, good⟩ := compare_all h (p := p) hp
  let S : Set (Oracle × Rows) := {z | compares F j z.1 z.2 (f z.1)}
  have hs : MeasurableSet S := mCompares hF j measurable_fst measurable_snd
    (hf.comp measurable_fst)
  have eq : {X | deg (f X) = π (deg X)} = (small S V)ᶜ := by
    ext X
    change deg (f X) = π (deg X) ↔ _
    rw [← hp X]
    exact comparison_iff ho hne (good X) (f X)
  rw [eq]
  exact (measurable_small hs V ho).compl

theorem Covers.genericLift {π : Degree ≃o Degree} {g : Family}
    (h : Covers π g) : GenericLift π := by
  obtain ⟨f, hf, hsel⟩ := select g (fun X Y => deg Y = π (deg X))
    h.measurable (fun e => measurable_correct h (h.measurable e))
  exact ⟨f, hf, h.guess_image.mono fun X hx => hsel X hx⟩

end LinRep
