module
public import LinearDegrees.BorelGenericMeet
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Countable sections via a simultaneous splitting argument.
For a finite family of witness sets, largeness means that over one
common input each set can avoid any given countable family of graphs. -/
@[expose] public section
namespace Lin.Lusin
open MeasureTheory Set LinRep

abbrev W := ℕ → ℕ
abbrev Plot := {f : Oracle → Oracle // Measurable f}
abbrev Node (n : ℕ) := Fin n → Bool
abbrev Pairing (ι : Type) := ι → Bool → W

variable {ι : Type} [Fintype ι]

def Fits (p q : W → Oracle) (S : ι → Set W) (J : Finset ι) (D : Set Plot)
    (x : Oracle) (w : Pairing ι) : Prop :=
  (∀ i b, w i b ∈ S i ∧ p (w i b) = x ∧ ∀ f : D, q (w i b) ≠ f.val.val x) ∧
    ∀ i : J, q (w i.val false) ≠ q (w i.val true)

def Large (p q : W → Oracle) (S : ι → Set W) (J : Finset ι) : Prop :=
  ∀ D : Set Plot, D.Countable → ∃ x w, Fits p q S J D x w

variable {p q : W → Oracle} {S : ι → Set W} {J : Finset ι}

omit [Fintype ι] in
theorem Fits.shrink {x w D D'} (h : Fits p q S J D x w) (sub : D' ⊆ D) :
    Fits p q S J D' x w := by
  exact ⟨fun i b => ⟨(h.1 i b).1,(h.1 i b).2.1,
    fun f => (h.1 i b).2.2 ⟨f.val,sub f.property⟩⟩,h.2⟩

theorem mAnd {X : Type} [MeasurableSpace X] {P Q : X → Prop} (h : MeasurableSet {x | P x})
    (k : MeasurableSet {x | Q x}) : MeasurableSet {x | P x ∧ Q x} := h.inter k

theorem analytic_bit (hp : Continuous p) (hq : Continuous q) (hs : ∀ i, IsClosed (S i))
    (J : Finset ι) (D : Set Plot) (hd : D.Countable) (j : ι) (n : ℕ) (b : Bool) :
    AnalyticSet {x | ∃ w, Fits p q S J D x w ∧ q (w j false) n = b} := by
  let _ := hd.to_subtype
  let T := {z : Oracle × Pairing ι | Fits p q S J D z.1 z.2 ∧ q (z.2 j false) n = b}
  have ev (i : ι) (a : Bool) : Measurable fun z : Oracle × Pairing ι => z.2 i a :=
    (measurable_pi_apply a).comp ((measurable_pi_apply i).comp measurable_snd)
  have hT : MeasurableSet T := by
    unfold T Fits
    refine mAnd (mAnd (mAll fun (i : ι) => mAll fun (a : Bool) => ?_)
      (mAll fun (i : J) => ?_)) ?_
    · refine mAnd ((ev i a) (hs i).measurableSet)
        (mAnd (measurableSet_eq_fun (hp.measurable.comp (ev i a)) measurable_fst)
          (mAll fun (f : D) => ?_))
      exact (measurableSet_eq_fun (hq.measurable.comp (ev i a))
        (f.val.property.comp measurable_fst)).compl
    · exact (measurableSet_eq_fun (hq.measurable.comp (ev i.val false))
        (hq.measurable.comp (ev i.val true))).compl
    · exact measurableSet_eq_fun ((measurable_pi_apply n).comp
        (hq.measurable.comp (ev j false))) measurable_const
  have e : {x | ∃ w, Fits p q S J D x w ∧ q (w j false) n = b} = Prod.fst '' T := by
    ext x
    exact ⟨fun ⟨w,h⟩ => ⟨(x,w),h,rfl⟩,fun ⟨⟨_,w⟩,h,rfl⟩ => ⟨w,h⟩⟩
  rw [e]
  exact hT.analyticSet_image measurable_fst

theorem split_one [DecidableEq ι] (hp : Continuous p) (hq : Continuous q)
    (hs : ∀ i, IsClosed (S i)) (h : Large p q S J) (j : ι) :
    Large p q S (insert j J) := by
  classical
  intro D hd
  by_contra bad
  have unique {x w v} (a : Fits p q S J D x w) (c : Fits p q S J D x v) :
      q (w j false) = q (v j false) := by
    by_contra ne
    let u : Pairing ι := fun i b => if i = j ∧ b = true then v i false else w i b
    apply bad
    refine ⟨x,u,?_,?_⟩
    · intro i b
      unfold u
      split
      · exact c.1 _ _
      · exact a.1 _ _
    · rintro ⟨i,hi⟩
      by_cases e : i = j
      · simpa [u,e] using ne
      · simpa [u,e] using a.2 ⟨i,(Finset.mem_insert.mp hi).resolve_left e⟩
  have sep (n : ℕ) := (analytic_bit hp hq hs J D hd j n true).measurablySeparable
    (analytic_bit hp hq hs J D hd j n false) (by
      rw [Set.disjoint_left]
      rintro x ⟨w,hw,e⟩ ⟨v,hv,k⟩
      rw [unique hw hv,k] at e
      contradiction)
  unfold MeasurablySeparable at sep
  choose U hu hv hm using sep
  let f : Oracle → Oracle := fun x n => decide (x ∈ U n)
  have mf : Measurable f := by
    refine measurable_pi_iff.mpr fun n => measurable_to_bool ?_
    simpa [Set.preimage,f] using hm n
  let F : Plot := ⟨f,mf⟩
  obtain ⟨x,w,hw⟩ := h (insert F D) (hd.insert _)
  have hw' : Fits p q S J D x w := hw.shrink (subset_insert _ _)
  apply (hw.1 j false).2.2 ⟨F,mem_insert _ _⟩
  change q (w j false) = f x
  funext n
  cases e : q (w j false) n with
  | true => simp [f,hu n (show x ∈ _ from ⟨w,hw',e⟩)]
  | false =>
    have hn : x ∉ U n := fun hx => Set.disjoint_left.mp (hv n) ⟨w,hw',e⟩ hx
    simp [f,hn]

end Lin.Lusin
