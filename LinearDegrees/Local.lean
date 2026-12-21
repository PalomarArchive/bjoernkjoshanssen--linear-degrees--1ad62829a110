module
public import LinearDegrees.Representation

/-! Local uniformization and differences of a generic lift. -/
@[expose] public section
namespace Lin
open LinRep Filter Topology

theorem plus_assoc (a b c : Oracle) : plus (plus a b) c = plus a (plus b c) := by
  funext i; simp [plus]

theorem plus_self (x : Oracle) : plus x x = zero := by funext i; simp [plus,zero]

theorem plus_swap (x y z : Oracle) : plus (plus x y) z = plus (plus x z) y := by
  rw [plus_assoc,plus_comm y,← plus_assoc]

theorem open_add (h : Oracle) : IsOpenMap (fun x => plus x h) :=
  IsOpenMap.of_inverse (continuous_plus_const_right h) (fun x => cancel_plus x h)
    (fun x => cancel_plus x h)

theorem open_sum : IsOpenMap (fun p : Oracle × Oracle => plus p.1 p.2) := by
  apply IsOpenMap.of_sections
  intro p
  exact ⟨fun x => (plus x p.2,p.2),
    ((continuous_plus_const_right p.2).prodMk continuous_const).continuousAt,
    Prod.ext (cancel_plus _ _) rfl,fun x => cancel_plus _ _⟩

theorem translated {P : Oracle → Prop} (h : ∀ᶠ x in residual Oracle, P x) (a : Oracle) :
    ∀ᶠ x in residual Oracle, P (plus x a) :=
  (tendsto_residual_of_isOpenMap (continuous_plus_const_right _) (open_add a)).eventually h

theorem patch_deg (n : ℕ) (a x : Oracle) : deg (patch n a x) = deg x := by
  apply le_antisymm (patch_le _ _ _)
  have e : patch n x (patch n a x) = x := by funext i; by_cases h : i < n <;> simp [patch,h]
  simpa only [e] using patch_le n x (patch n a x)

theorem patch_continuous (n : ℕ) (a : Oracle) : Continuous (patch n a) := by
  apply continuous_pi
  intro i
  by_cases h : i < n
  · simpa only [patch,ite_eq_left h] using (continuous_const (X := Oracle) (y := a i))
  · simpa only [patch,ite_eq_right h] using (show Continuous (fun x : Oracle => x i) from continuous_apply i)

theorem patch_open (n : ℕ) (a : Oracle) : IsOpenMap (patch n a) := by
  intro U ho
  refine isOpen_iff_forall_mem_open.mpr ?_
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨k,hk⟩ := exists_cyl_subset ho hx
  refine ⟨PiNat.cylinder (patch n a x) (max k n),?_,PiNat.isOpen_cylinder _ _ _,
    PiNat.self_mem_cylinder _ _⟩
  intro y hy
  refine ⟨patch n x y,hk ?_,?_⟩
  · intro i hi
    have h := hy i (lt_of_lt_of_le hi (le_max_left _ _))
    by_cases e : i < n <;> simp [patch,e] at h ⊢
    exact h
  · funext i
    by_cases e : i < n
    · have h := hy i (lt_of_lt_of_le e (le_max_right _ _))
      simpa [patch,e] using h.symm
    · simp [patch,e]

theorem localize_countable {X ι : Type} [TopologicalSpace X] [BaireSpace X] [Nonempty X]
    [Countable ι] [MeasurableSpace X] [BorelSpace X] {P : ι → X → Prop}
    (hm : ∀ i, MeasurableSet {x | P i x}) (h : ∀ᶠ x in residual X, ∃ i, P i x) :
    ∃ i, ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ ∀ᶠ x in residual X, x ∈ U → P i x := by
  have some : ∃ i, ¬ ∀ᶠ x in residual X, x ∈ Set.univ → ¬ P i x := by
    by_contra k
    obtain ⟨x,_,⟨i,hi⟩,hx⟩ := hit (h.and (eventually_countable_forall.mpr
      (not_exists_not.mp k))) isOpen_univ Set.univ_nonempty
    exact hx i (Set.mem_univ _) hi
  obtain ⟨i,hi⟩ := some
  obtain ⟨U,ho,ne,_,hu⟩ := localize (hm i).baireMeasurableSet isOpen_univ hi
  exact ⟨i,U,ho,ne,hu⟩

theorem uniform {X : Type} [TopologicalSpace X] [BaireSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] {f g : X → Oracle}
    (hf : Measurable f) (hg : Measurable g)
    (h : ∀ᶠ x in residual X, deg (f x) ≤ deg (g x)) :
    ∃ e : Code, ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧
      ∀ᶠ x in residual X, x ∈ U → f x = e.val (g x) := by
  refine localize_countable (P := fun e : Code => fun x => f x = e.val (g x))
    (fun e => measurableSet_eq_fun hf (e.property.continuous.measurable.comp hg)) ?_
  filter_upwards [h] with x hx
  obtain ⟨e,he,k⟩ := deg_le.mp hx
  exact ⟨⟨e,he⟩,k.symm⟩

def Represents (π : Degree ≃o Degree) (f : Oracle → Oracle) :=
  ∀ᶠ x in residual Oracle, deg (f x) = π (deg x)

theorem sum_rectangle (π : Degree ≃o Degree) :
    ∃ F P Q : Oracle → Oracle, Measurable F ∧ Represents π F ∧
    ∃ e : Code, ∀ᶠ z in residual (Oracle × Oracle),
      F (plus z.1 z.2) = e.val (Lin.join (P z.1) (Q z.2)) := by
  obtain ⟨f,hf,h⟩ := generic_lift π
  have lower : ∀ᶠ z in residual (Oracle × Oracle),
      deg (f (plus z.1 z.2)) ≤ deg (Lin.join (f z.1) (f z.2)) := by
    filter_upwards [(tendsto_residual_of_isOpenMap continuous_plus open_sum).eventually h,
      (tendsto_residual_of_isOpenMap continuous_fst isOpenMap_fst).eventually h,
      (tendsto_residual_of_isOpenMap continuous_snd isOpenMap_snd).eventually h] with z hs hx hy
    rw [hs,deg_join,hx,hy,← π.map_sup]
    exact π.monotone (deg_plus le_sup_left le_sup_right)
  obtain ⟨e,U,ho,⟨⟨a,b⟩,hab⟩,he⟩ := uniform
    (hf.comp continuous_plus.measurable) (mJoin (hf.comp measurable_fst) (hf.comp measurable_snd)) lower
  obtain ⟨V,W,hv,hw,ha,hb,sub⟩ := isOpen_prod_iff.mp ho a b hab
  obtain ⟨l,hl⟩ := exists_cyl_subset hv ha
  obtain ⟨m,hm⟩ := exists_cyl_subset hw hb
  let k := max l m
  refine ⟨f ∘ patch k (plus a b),f ∘ patch k a,f ∘ patch k b,
    hf.comp (patch_continuous _ _).measurable,?_,e,?_⟩
  · filter_upwards [(tendsto_residual_of_isOpenMap (patch_continuous k (plus a b))
      (patch_open _ _)).eventually h] with x hx
    simpa only [Function.comp_apply,patch_deg] using hx
  · filter_upwards [(tendsto_residual_of_isOpenMap
      ((patch_continuous k a).prodMap (patch_continuous k b))
      ((patch_open _ _).prodMap (patch_open _ _))).eventually he] with z hz
    have hz' := hz (sub ⟨hl (fun i hi => ite_eq_left (lt_of_lt_of_le hi (le_max_left _ _))),
      hm (fun i hi => ite_eq_left (lt_of_lt_of_le hi (le_max_right _ _)))⟩)
    have eq : patch k (plus a b) (plus z.1 z.2) =
        plus (patch k a z.1) (patch k b z.2) := by
      funext i; by_cases hi : i < k <;> simp [plus,patch,hi]
    simp only [Function.comp_apply,eq]
    exact hz'

end Lin
