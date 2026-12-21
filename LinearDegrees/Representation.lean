module
public import LinearDegrees.Lusin
public import LinearDegrees.Candidates
public import LinearDegrees.BorelRigidity

/-! From the transported test to a Borel function representing an
arbitrary automorphism on a comeager set. -/
@[expose] public section
namespace Lin
open LinRep MeasureTheory Filter

section Codes
variable {X : Type} [MeasurableSpace X]

def Coded (a : X → Degree) := ∃ f : X → Oracle, Measurable f ∧ ∀ x, deg (f x) = a x

theorem coded {f : X → Oracle} (h : Measurable f) : Coded fun x => deg (f x) :=
  ⟨f,h,fun _ => rfl⟩

theorem fixed (d : Degree) : Coded (fun _ : X => d) := by
  obtain ⟨x,rfl⟩ := deg_surjective d
  exact coded measurable_const

variable {a b c : X → Degree}

theorem Coded.sup (ha : Coded a) (hb : Coded b) : Coded fun x => a x ⊔ b x := by
  obtain ⟨f,hf,e⟩ := ha
  obtain ⟨g,hg,k⟩ := hb
  exact ⟨_,mJoin hf hg,fun x => by rw [deg_join,e,k]⟩

theorem mLe (ha : Coded a) (hb : Coded b) : MeasurableSet {x | a x ≤ b x} := by
  obtain ⟨f,hf,e⟩ := ha
  obtain ⟨g,hg,k⟩ := hb
  simp only [← e,← k,deg_le]
  exact mRed hf hg

theorem mInf (ha : Coded a) (hb : Coded b) (hc : Coded c) :
    MeasurableSet {x | Meet (a x) (b x) (c x)} := by
  obtain ⟨f,hf,e⟩ := ha
  obtain ⟨g,hg,k⟩ := hb
  obtain ⟨r,hr,l⟩ := hc
  simp only [← e,← k,← l]
  exact mMeet hf hg hr

theorem mDisj (ha : Coded a) (hb : Coded b) :
    MeasurableSet {x | Disjoint (a x) (b x)} := by
  have e (x) : Disjoint (a x) (b x) ↔ Meet (a x) (b x) ⊥ :=
    ⟨fun h _ => ⟨fun m => ⟨m.trans bot_le,m.trans bot_le⟩,fun k => h k.1 k.2⟩,
      fun h _ m n => (h _).mpr ⟨m,n⟩⟩
  simp only [e]
  exact mInf ha hb (fixed _)

theorem bit_code (k : Bool → Degree) {b : X → Bool} (h : Measurable b) :
    Coded (fun x => k (b x)) := by
  choose f hf using fun i => deg_surjective (k i)
  exact ⟨_,(measurable_of_countable f).comp h,fun x => hf _⟩
end Codes

abbrev Input := (Oracle × Oracle) × Oracle × Oracle × Oracle × Oracle

def claims (p : Params) (r : Input) : Prop :=
  let U := deg r.1.1
  let z := r.1.2
  let s := deg r.2.1
  let F := deg r.2.2.1
  let G := deg r.2.2.2.1
  let w := deg r.2.2.2.2
  U ≤ s ∧ p.J ≤ s ∧ p.A ≤ F ⊔ U ∧ p.A ≤ G ⊔ s ∧
    Disjoint w s ∧ Meet (p.E ⊔ G) (p.B ⊔ s) w ∧ Meet (p.T ⊔ F) (p.B ⊔ s) w ∧
    ∀ n, Disjoint (p.K (z n)) s ∧ Meet (p.C n ⊔ G) (p.B ⊔ s) (p.K (z n))

theorem claims_measurable (p : Params) : MeasurableSet {r | claims p r} := by
  have u := coded (show Measurable (fun r : Input => r.1.1) from measurable_fst.fst)
  have s := coded (show Measurable (fun r : Input => r.2.1) from measurable_snd.fst)
  have f := coded (show Measurable (fun r : Input => r.2.2.1) from measurable_snd.snd.fst)
  have g := coded (show Measurable (fun r : Input => r.2.2.2.1) from measurable_snd.snd.snd.fst)
  have w := coded (show Measurable (fun r : Input => r.2.2.2.2) from measurable_snd.snd.snd.snd)
  have b := (fixed p.B).sup s
  unfold claims
  refine Lusin.mAnd (mLe u s) (Lusin.mAnd (mLe (fixed _) s) (Lusin.mAnd (mLe (fixed _) (f.sup u))
    (Lusin.mAnd (mLe (fixed _) (g.sup s)) (Lusin.mAnd (mDisj w s)
    (Lusin.mAnd (mInf ((fixed _).sup g) b w) (Lusin.mAnd (mInf ((fixed _).sup f) b w)
      (mAll fun n => ?_)))))))
  have k := bit_code p.K (show Measurable (fun r : Input => r.1.2 n) from
    (measurable_pi_apply n).comp measurable_fst.snd)
  exact Lusin.mAnd (mDisj k s) (mInf ((fixed _).sup g) b k)

theorem analytic_test (p : Params) :
    AnalyticSet {r : Oracle × Oracle | Test p (deg r.1) r.2} := by
  let _ : PolishSpace Oracle := PolishSpace.mk
  have eq : {r : Oracle × Oracle | Test p (deg r.1) r.2} =
      Prod.fst '' {r | claims p r} := by
    ext ⟨x,z⟩
    constructor
    · rintro ⟨s,F,G,w,h⟩
      obtain ⟨a,rfl⟩ := deg_surjective s
      obtain ⟨b,rfl⟩ := deg_surjective F
      obtain ⟨c,rfl⟩ := deg_surjective G
      obtain ⟨d,rfl⟩ := deg_surjective w
      exact ⟨((x,z),a,b,c,d),h,rfl⟩
    · rintro ⟨⟨_,a,b,c,d⟩,h,e⟩
      change Test p _ _
      change _ = (x,z) at e
      subst_vars
      exact ⟨deg a,deg b,deg c,deg d,h⟩
  rw [eq]
  exact (claims_measurable p).analyticSet_image measurable_fst

theorem exists_cover (π : Degree ≃o Degree) : ∃ g, Covers π g := by
  obtain ⟨p,hc,hg⟩ := candidate_test π
  obtain ⟨f,hf,cover⟩ := Lusin.cover (analytic_test p) hc
  refine ⟨f,hf,?_⟩
  filter_upwards [hg] with x hx
  obtain ⟨y,hy⟩ := deg_surjective (π (deg x))
  obtain ⟨i,hi⟩ := cover x y (hx y hy)
  exact ⟨i,by rwa [hi]⟩

theorem generic_lift (π : Degree ≃o Degree) : GenericLift π := by
  obtain ⟨_,h⟩ := exists_cover π
  exact h.genericLift

end Lin
