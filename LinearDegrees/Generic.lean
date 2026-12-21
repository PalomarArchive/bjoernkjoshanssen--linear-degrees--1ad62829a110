module
public import LinearDegrees.Test
public import LinearDegrees.BorelCategoryQuantifier

@[expose] public section
namespace Lin
open Filter LinRep

theorem patch_le (k : ℕ) (p x : Oracle) : deg (patch k p x) ≤ deg x := by
  let c := patch k (plus p x) zero
  have eq : patch k p x = plus c x := by
    funext i
    simp only [plus,patch,c,zero]
    by_cases h : i < k <;> simp [h]
  rw [eq]
  exact deg_plus (computable_le (computable_patch _ _) _) le_rfl

theorem free_of_local {f} (hf : Affine f) {u : Set Oracle} (ho : IsOpen u)
    {a : Oracle} (ha : a ∈ u) (h : ∀ y ∈ u, f y = f a) (x : Oracle) :
    Computable (f x) := by
  obtain ⟨k,hk⟩ := exists_cyl_subset ho ha
  have hp (y : Oracle) : f (patch k a y) = f a :=
    h _ (hk fun i hi => by simp [patch,hi])
  have ca : Computable (f a) := hp zero ▸ hf.apply_comp (computable_patch a k)
  let c := patch k (plus a x) zero
  have e : plus (patch k a x) c = x := by
    funext i
    by_cases hi : i < k <;> simp [c,plus,patch,zero,hi]
  have cx : Computable (f (plus (patch k a x) c)) := by
    rw [hf.add,hp]
    exact xor_comp ca (xor_comp (hf.apply_comp (computable_patch _ _))
      (hf.apply_comp (Computable.const _)))
  rwa [e] at cx

theorem generic_free (u : Degree) :
    ∀ᶠ a in residual Oracle, Free a ∧ Disjoint (deg a) u := by
  obtain ⟨x,rfl⟩ := deg_surjective u
  have all : ∀ᶠ a in residual Oracle, ∀ f d : Code, f.val a = d.val x →
      ∀ y, Computable (f.val y) := by
    refine eventually_countable_forall.mpr fun f =>
      eventually_countable_forall.mpr fun d => ?_
    filter_upwards [locally_equal f.property.continuous
      (continuous_const (y := d.val x))] with a h e
    obtain ⟨U,ho,ha,k⟩ := h e
    exact free_of_local f.property ho ha fun y hy => (k y hy).trans e.symm
  filter_upwards [all] with a h
  constructor
  · intro f hf hc
    exact h ⟨f,hf⟩ ⟨_,constant hc⟩ rfl
  · intro z hz hx
    obtain ⟨w,rfl⟩ := deg_surjective z
    obtain ⟨f,hf,rfl⟩ := deg_le.mp hz
    obtain ⟨g,hg,e⟩ := deg_le.mp hx
    exact is_comp.mpr (h ⟨f,hf⟩ ⟨g,hg⟩ e.symm a)

theorem swap_disjoint {a b c : Degree} (h : Disjoint a (b ⊔ c))
    (k : Disjoint b c) : Disjoint b (a ⊔ c) := by
  intro d hd he
  obtain ⟨z,rfl⟩ := deg_surjective d
  obtain ⟨x,y,hx,hy,rfl⟩ := Lin.split he
  have m := deg_plus (hd.trans (le_sup_left (b := c))) (hy.trans le_sup_right)
  rw [cancel_plus] at m
  exact k hd (deg_plus ((h hx m).trans bot_le) hy)

theorem generic_transport (π : Degree ≃o Degree) {a b j : Degree}
    (da : Disjoint a (b ⊔ j)) (db : Disjoint b j) :
    ∀ᶠ y in residual Oracle, Disjoint a (b ⊔ (π (deg y) ⊔ j)) ∧
      Disjoint b (π (deg y) ⊔ j) := by
  filter_upwards [generic_free (π.symm (a ⊔ (b ⊔ j)))] with y h
  have d := disj_map π h.2
  rw [OrderIso.apply_symm_apply] at d
  have k := swap_disjoint d da
  rw [sup_left_comm] at k
  exact ⟨k,swap_disjoint (d.mono_right le_sup_right) db⟩

theorem transported_countable (π : Degree ≃o Degree) (a b y : Oracle) :
    Countable {z // Test ((params a b).map π.symm) (deg y) z} := by
  simp only [transport]
  exact test_countable _ _ _

end Lin
