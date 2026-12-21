module
public import LinearDegrees.LusinTree

/-! Lusin's covering theorem for analytic relations on binary sequence
space, deduced from Borel separation by simultaneous splitting. -/
public section
namespace Lin.Lusin
open MeasureTheory Set

theorem cantor_uncountable (h : Countable Oracle) : False := by
  obtain ⟨e,he⟩ := exists_surjective_nat Oracle
  obtain ⟨n,hn⟩ := he (fun i => !(e i i))
  have bad := congrFun hn n
  cases u : e n n <;> simp [u] at bad

theorem cover {s : Set (Oracle × Oracle)} (hs : AnalyticSet s)
    (hc : ∀ x, Countable {y // (x,y) ∈ s}) :
    ∃ f : ℕ → Oracle → Oracle, (∀ i, Measurable (f i)) ∧
      ∀ x y, (x,y) ∈ s → ∃ i, f i x = y := by
  classical
  obtain ⟨Z,_,_,r,hr,rfl⟩ := analyticSet_iff_exists_polishSpace_range.mp hs
  cases isEmpty_or_nonempty Z with
  | inl h => exact ⟨fun _ _ => fun _ => false,fun _ => measurable_const,by simp⟩
  | inr h =>
    obtain ⟨g,hg,surj⟩ := PolishSpace.exists_nat_nat_continuous_surjective Z
    let f := r ∘ g
    have hf := hr.comp hg
    rw [← surj.range_comp r] at hc ⊢
    let p := fun w => (f w).1
    let q := fun w => (f w).2
    have small : ¬ Large p q (fun _ : Node 0 => Set.univ) ∅ := by
      intro h
      let root : Level p q 0 := ⟨_,fun _ => isClosed_univ,h⟩
      obtain ⟨x,g,hg,hi⟩ := common_fiber hf.fst hf.snd root
      let _ := hc x
      let lift : Oracle → {y // (x,y) ∈ Set.range f} := fun z =>
        ⟨q (g z),g z,by rw [← hg z]⟩
      have inj : Function.Injective lift := fun _ _ e => hi (congrArg
        (fun t : {y // (x,y) ∈ Set.range f} => t.val) e)
      exact cantor_uncountable inj.countable
    unfold Large at small
    push Not at small
    obtain ⟨D,hd,hD⟩ := small
    let z : Plot := ⟨fun _ _ => false,measurable_const⟩
    obtain ⟨e,he⟩ := (hd.insert z).exists_eq_range (Set.insert_nonempty _ _)
    refine ⟨fun i => (e i).val,fun i => (e i).property,?_⟩
    rintro x y ⟨w,hw⟩
    have eq : (p w,q w) = (x,y) := hw
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    by_contra! hn
    apply hD (p w) (fun _ _ => w)
    refine ⟨fun _ _ => ⟨Set.mem_univ _,rfl,?_⟩,?_⟩
    · intro t h
      have ht : t.val ∈ Set.range e := he ▸ Set.mem_insert_of_mem z t.property
      obtain ⟨i,hi⟩ := ht
      apply hn i
      rw [hi]
      exact h.symm
    · rintro ⟨i,hi⟩
      simp at hi

end Lin.Lusin
