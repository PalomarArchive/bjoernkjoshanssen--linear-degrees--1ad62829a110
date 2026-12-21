module
public import LinearDegrees.Variation

/-! The parameterized order test covers the graph of every automorphism
on a residual set of inputs, with countable sections everywhere. -/
@[expose] public section
namespace Lin
open Filter LinRep

theorem array_avoid (x : Oracle) (d : Degree) :
    ∃ g, observe g = predict x ∧ Reads g x ∧
      ∀ t, t ≤ deg g → t ≤ d → t ≤ deg x ⊔ deg marker := by
  obtain ⟨z,rfl⟩ := deg_surjective d
  have all : ∀ᶠ v in residual (ℕ → ℕ), ∀ f r : Code, f.val (vary x v) = r.val z →
      deg (f.val (vary x v)) ≤ deg x ⊔ deg marker := by
    refine eventually_countable_forall.mpr fun f =>
      eventually_countable_forall.mpr fun r => ?_
    filter_upwards [locally_equal (f.property.continuous.comp (vary_continuous x))
      (continuous_const (y := r.val z))] with v h e
    obtain ⟨U,ho,hv,k⟩ := h e
    exact fixed_output f.property ho hv fun w hw => (k w hw).trans e.symm
  obtain ⟨v,_,h⟩ := hit all isOpen_univ Set.univ_nonempty
  refine ⟨_,vary_observe x v,vary_reads x v,?_⟩
  intro t ht hd
  obtain ⟨u,rfl⟩ := deg_surjective t
  obtain ⟨f,hf,rfl⟩ := deg_le.mp ht
  obtain ⟨r,hr,e⟩ := deg_le.mp hd
  exact h ⟨f,hf⟩ ⟨r,hr⟩ e.symm

theorem avoid_sum {a b u v : Degree} (h : Disjoint a b) (hu : u ≤ b)
    (k : ∀ t, t ≤ v → t ≤ a ⊔ b → t ≤ u) : Disjoint a (b ⊔ v) := by
  intro d hd hk
  obtain ⟨z,rfl⟩ := deg_surjective d
  obtain ⟨x,y,hx,hy,rfl⟩ := Lin.split hk
  have m := deg_plus (hx.trans (le_sup_right (a := a))) (hd.trans le_sup_left)
  rw [plus_cancel] at m
  exact h hd (deg_plus hx ((k _ hy m).trans hu))

theorem test_complete {a b x : Oracle} (ha : Free a) (hb : Free b)
    (da : Disjoint (deg a) (deg b ⊔ (deg x ⊔ deg marker)))
    (db : Disjoint (deg b) (deg x ⊔ deg marker)) : Test (params a b) (deg x) x := by
  let u := deg x ⊔ deg marker
  obtain ⟨g,obs,hr,h⟩ := array_avoid x (deg a ⊔ (deg b ⊔ u))
  have da' := avoid_sum da (show u ≤ deg b ⊔ u from le_sup_right) h
  rw [sup_assoc (deg b)] at da'
  have db' := avoid_sum db (le_refl u) (fun t ht hd => h t ht (hd.trans le_sup_right))
  exact test_of_array ha hb da' db' (le_sup_left.trans le_sup_left)
    (le_sup_right.trans le_sup_left) le_sup_right obs hr

theorem candidate_test (π : Degree ≃o Degree) :
    ∃ p : Params, (∀ y, Countable {z // Test p (deg y) z}) ∧
      ∀ᶠ y in residual Oracle, ∀ z, deg z = π (deg y) → Test p (deg y) z := by
  obtain ⟨b,_,hb,db⟩ := hit (generic_free (deg marker)) isOpen_univ Set.univ_nonempty
  obtain ⟨a,_,ha,da⟩ := hit (generic_free (deg b ⊔ deg marker)) isOpen_univ Set.univ_nonempty
  refine ⟨(params a b).map π.symm,transported_countable π a b,?_⟩
  filter_upwards [generic_transport π da db] with y h z hz
  rw [transport,← hz]
  rw [← hz] at h
  exact test_complete ha hb h.1 h.2

end Lin
