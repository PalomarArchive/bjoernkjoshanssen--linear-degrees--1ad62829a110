module
public import LinearDegrees.Difference

@[expose] public section
namespace Lin
open LinRep Filter Topology

def tail (x : Oracle) : Oracle := fun i => x (i+1)

theorem tail_affine : Affine tail := query Computable.succ

theorem tail_open : IsOpenMap tail := by
  apply IsOpenMap.of_sections
  intro x
  let s := fun (y : Oracle) (i : ℕ) => Nat.casesOn (motive := fun _ => Bool) i (x 0) y
  refine ⟨s,Continuous.continuousAt ?_,?_,fun y => rfl⟩
  · refine continuous_pi fun i => ?_
    cases i
    · exact continuous_const
    · exact continuous_apply _
  · funext i; cases i <;> rfl

def Vanish (n : ℕ) (x : Oracle) := ∀ i < n, x i = false

theorem region {U : Set Oracle} (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ n, ∀ h, Vanish n h → (U ∩ (fun x => plus x h) ⁻¹' U).Nonempty := by
  obtain ⟨u,hu⟩ := hne
  obtain ⟨n,hn⟩ := exists_cyl_subset ho hu
  exact ⟨n,fun h hh => ⟨u,hu,hn (Y := plus u h) fun i hi => by simp [plus,hh i hi]⟩⟩

theorem remove_parameter {a : Degree} {h : Oracle}
    (k : ∀ᶠ x in residual Oracle, a ≤ deg x ⊔ deg h) : a ≤ deg h := by
  obtain ⟨z,rfl⟩ := deg_surjective a
  have all : ∀ᶠ x in residual Oracle, ∀ f : Code, f.val (Lin.join x h) = z → deg z ≤ deg h := by
    refine eventually_countable_forall.mpr fun f => ?_
    filter_upwards [locally_equal (f.property.continuous.comp
      (continuous_join.comp (continuous_id.prodMk (continuous_const (y := h)))))
      (continuous_const (y := z))] with x hx e
    obtain ⟨U,ho,hu,hf⟩ := hx e
    obtain ⟨y,hy,cy⟩ := perturb continuous_id ho hu
    rw [← show f.val (Lin.join y h) = z from hf y hy]
    exact (f.property.le _).trans (Lin.join_le (computable_le cy _) le_rfl)
  obtain ⟨x,_,hx,ha⟩ := hit (k.and all) isOpen_univ Set.univ_nonempty
  rw [← deg_join] at hx
  obtain ⟨f,hf,e⟩ := deg_le.mp hx
  exact ha ⟨f,hf⟩ e

namespace Lift
variable {π : Degree ≃o Degree} (r : Lift π)

theorem add (x y : Oracle) : r.L (plus x y) = plus (r.L x) (r.L y) := by
  obtain ⟨a,_,e,h,k⟩ := hit ((r.delta (plus x y)).and
    ((r.delta x).and (translated (r.delta y) x))) isOpen_univ Set.univ_nonempty
  rw [← e,← h,← k]
  unfold diff
  rw [plus_assoc a x y]
  funext i; simp only [plus]
  cases r.F (plus a (plus x y)) i <;> cases r.F a i <;> cases r.F (plus a x) i <;> rfl

theorem upper (x : Oracle) : deg (r.L x) ≤ π (deg x) := by
  suffices π.symm (deg (r.L x)) ≤ deg x by simpa using π.monotone this
  apply remove_parameter
  have rep := r.rep
  unfold Represents at rep
  filter_upwards [rep,translated rep x,r.delta x] with y hy hxy hd
  rw [← hd]
  have le := deg_plus (hxy.le.trans (π.monotone
    (show deg (plus y x) ≤ deg y ⊔ deg x from deg_plus le_sup_left le_sup_right)))
    (hy.le.trans (π.monotone le_sup_left))
  simpa [diff] using π.symm.monotone le

theorem computable {x : Oracle} (hx : Computable x) : Computable (r.L x) := by
  apply is_comp.mp
  exact (r.upper x).trans (by simpa using π.monotone (is_comp.mpr hx))

theorem finite_row (j : ℕ) : ∃ m, ∀ x, Vanish m x → r.L x j = false := by
  obtain ⟨b,U,ho,ne,hb⟩ := bit_region r.meas j
  obtain ⟨n,hn⟩ := region ho ne
  refine ⟨n,?_⟩
  intro x hx
  obtain ⟨a,⟨h,k⟩,e,l,t⟩ := hit ((r.delta x).and (hb.and (translated hb x)))
    (ho.inter (ho.preimage (continuous_plus_const_right x))) (hn x hx)
  rw [← e]
  simp only [diff,plus,l h,t k,Bool.xor_self]

theorem kernel {x : Oracle} (hx : r.L x = zero) : Computable x := by
  apply is_comp.mp
  change deg x ≤ deg zero
  apply remove_parameter
  have rep := r.rep
  unfold Represents at rep
  filter_upwards [rep,translated rep x,r.delta x] with y hy hxy hd
  have e : r.F (plus y x) = r.F y := by
    have he := congrArg (fun t => plus t (r.F y)) (hd.trans hx)
    simpa only [diff,cancel_plus,show plus zero (r.F y) = r.F y by rw [plus_comm,plus_zero]] using he
  have eq := π.injective (hxy.symm.trans ((congrArg deg e).trans hy))
  have le := deg_plus (x := y) (y := plus y x) (le_refl (deg y)) eq.le
  rw [plus_cancel] at le
  exact le.trans le_sup_left

theorem shift : ∃ (q : ℕ → List ℕ) (m : ℕ), Computable q ∧
    ∀ x, Vanish m x → ∀ i, r.L (tail x) i = parity (r.L x) (q i) := by
  have rep := r.rep
  unfold Represents at rep
  have lower : ∀ᶠ x in residual Oracle, deg (r.F (tail x)) ≤ deg (r.F x) := by
    filter_upwards [rep,(tendsto_residual_of_isOpenMap tail_affine.continuous tail_open).eventually rep]
      with x hx ht
    rw [ht,hx]
    exact π.monotone (tail_affine.le _)
  obtain ⟨e,U,ho,ne,he⟩ := uniform (r.meas.comp tail_affine.continuous.measurable) r.meas lower
  obtain ⟨m,hm⟩ := region ho ne
  obtain ⟨q,c,hq,_,ef⟩ := e.property
  refine ⟨q,m,hq,?_⟩
  intro x hx i
  have d := (tendsto_residual_of_isOpenMap tail_affine.continuous tail_open).eventually
    (r.delta (tail x))
  obtain ⟨y,⟨hu,hv⟩,a,b,k,l⟩ := hit ((r.delta x).and (d.and (he.and (translated he x))))
    (ho.inter (ho.preimage (continuous_plus_const_right x))) (hm x hx)
  have t : r.L (tail x) = plus (e.val (r.F (plus y x))) (e.val (r.F y)) := by
    rw [← b,← l hv,← k hu]; rfl
  rw [t,← a]
  change Bool.xor (e.val _ i) (e.val _ i) = parity (fun j => Bool.xor (r.F (plus y x) j)
    (r.F y j)) (q i)
  rw [parity_xor,ef,ef]
  cases parity (r.F (plus y x)) (q i) <;> cases parity (r.F y) (q i) <;> cases c i <;> rfl

end Lift
end Lin
