module
/- Modified from btt-degrees for linear reducibility. See third_party. -/
/- The topology and degree operations for the Borel representation proof.
   Cylinder lemma adapted from tt-auto, RequestProject/TT/Cantor.lean.
   Apache-2.0. See third_party/tt-auto for license and attribution. -/
public import LinearDegrees.Operations
public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.MetricSpace.PiNat
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

@[expose] public section

namespace Lin
theorem continuous_xor {X : Type} [TopologicalSpace X] {f g : X → Bool}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => Bool.xor (f x) (g x) :=
  (show Continuous (fun p : Bool × Bool => Bool.xor p.1 p.2) from
    continuous_of_discreteTopology).comp (hf.prodMk hg)

theorem Affine.continuous {f} (h : Affine f) : Continuous f := by
  obtain ⟨q,c,_,_,he⟩ := h
  have hp : ∀ l, Continuous fun x => parity x l := by
    intro l
    induction l with
    | nil => exact continuous_const
    | cons i l ih => exact continuous_xor (continuous_apply i) ih
  refine continuous_pi fun i => ?_
  simp only [he]
  exact continuous_xor (hp _) continuous_const

def GenericLift (π : Degree ≃o Degree) : Prop :=
  ∃ f : Oracle → Oracle, Measurable f ∧ ∀ᶠ x in residual Oracle, deg (f x) = π (deg x)
end Lin

namespace LinRep
open Lin
def zeroBits : Oracle := fun _ => false

theorem deg_surjective : Function.Surjective deg := Quotient.exists_rep

theorem deg_eq_iff {x y : Oracle} : deg x = deg y ↔ Reduces x y ∧ Reduces y x :=
  le_antisymm_iff

theorem exists_cyl_subset {U : Set Oracle} (hU : IsOpen U) {X : Oracle} (hX : X ∈ U) :
    ∃ k : ℕ, ∀ {Y : Oracle}, (∀ i < k, Y i = X i) → Y ∈ U := by
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hU X hX
  refine ⟨I.sup id + 1, fun {Y} hY => hsub ?_⟩
  intro a ha
  have hlt : a < I.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) ha)
  rw [hY a hlt]
  exact (hu a ha).2

theorem continuous_join : Continuous fun p : Oracle × Oracle => Lin.join p.1 p.2 := by
  apply continuous_pi
  intro i
  unfold Lin.join
  cases i.bodd
  · exact (continuous_apply _).comp continuous_fst
  · exact (continuous_apply _).comp continuous_snd

theorem continuous_plus : Continuous fun p : Oracle × Oracle => plus p.1 p.2 := by
  have h : Continuous (fun p : Bool × Bool => Bool.xor p.1 p.2) := continuous_of_discreteTopology
  exact continuous_pi fun i => h.comp (f := fun p : Oracle × Oracle => (p.1 i, p.2 i)) (((continuous_apply i).comp continuous_fst).prodMk
    ((continuous_apply i).comp continuous_snd))

theorem continuous_plus_const_right (y : Oracle) : Continuous fun x => plus x y :=
  continuous_plus.comp (continuous_id.prodMk continuous_const)

theorem comp_red {x : Oracle} (h : Computable x) (y : Oracle) : Reduces x y :=
  ⟨_, constant h, rfl⟩

theorem join_reduces {x y z : Oracle} (h : Reduces x z) (k : Reduces y z) :
    Reduces (Lin.join x y) z := deg_le.mp (Lin.join_le (deg_le.mpr h) (deg_le.mpr k))

theorem join_mono {x y z w : Oracle} (h : Reduces x z) (k : Reduces y w) :
    Reduces (Lin.join x y) (Lin.join z w) :=
  join_reduces (h.trans (deg_le.mp (left_le_join _ _))) (k.trans (deg_le.mp (right_le_join _ _)))

theorem plus_reduces_join (x y : Oracle) : Reduces (plus x y) (Lin.join y x) :=
  deg_le.mp (deg_plus (right_le_join _ _) (left_le_join _ _))

theorem recover_summand (x y : Oracle) : Reduces y (Lin.join x (plus x y)) := by
  have h := plus_reduces_join (plus x y) x
  rwa [plus_comm x y, cancel_plus, plus_comm y x] at h
end LinRep
