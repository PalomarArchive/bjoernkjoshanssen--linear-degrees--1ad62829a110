module
public import LinearDegrees.Local

@[expose] public section
namespace Lin
open LinRep Filter Topology

def diff (F : Oracle → Oracle) (h x : Oracle) := plus (F (plus x h)) (F x)

theorem bit_region {f : Oracle → Oracle} (hf : Measurable f) (j : ℕ) :
    ∃ b : Bool, ∃ U : Set Oracle, IsOpen U ∧ U.Nonempty ∧
      ∀ᶠ x in residual Oracle, x ∈ U → f x j = b :=
  localize_countable (P := fun b x => f x j = b)
    (fun _ => measurableSet_eq_fun ((measurable_pi_apply j).comp hf) measurable_const)
    (Eventually.of_forall fun _ => ⟨_,rfl⟩)

theorem diff_independent {F P Q : Oracle → Oracle} {e : Code}
    (he : ∀ᶠ z in residual (Oracle × Oracle),
      F (plus z.1 z.2) = e.val (Lin.join (P z.1) (Q z.2))) (h : Oracle) :
    ∃ D : Oracle → Oracle, ∀ᶠ z in residual (Oracle × Oracle),
      diff F h (plus z.1 z.2) = D z.1 := by
  let a := fun x => Lin.join (plus (P (plus x h)) (P x)) zero
  refine ⟨fun x => plus (e.val (a x)) (e.val zero),?_⟩
  have k := tendsto_residual_of_isOpenMap
    ((continuous_plus_const_right h).prodMap (continuous_id (X := Oracle)))
    ((open_add h).prodMap IsOpenMap.id)
  filter_upwards [he,k.eventually he] with z hz hd
  change F (plus (plus z.1 h) z.2) = e.val (Lin.join (P (plus z.1 h)) (Q z.2)) at hd
  have eq : a z.1 = plus (Lin.join (P (plus z.1 h)) (Q z.2)) (Lin.join (P z.1) (Q z.2)) := by
    funext i; simp only [a,Lin.join,plus,zero]; cases i.bodd <;> simp
  unfold diff
  rw [plus_swap,hz,hd,eq,e.property.add,plus_assoc, cancel_plus]

theorem generic_constant {f D : Oracle → Oracle} (hf : Measurable f)
    (h : ∀ᶠ z in residual (Oracle × Oracle), f (plus z.1 z.2) = D z.1) :
    ∃ c, ∀ᶠ x in residual Oracle, f x = c := by
  have each (j : ℕ) : ∃ b, ∀ᶠ x in residual Oracle, f x j = b := by
    obtain ⟨b,U,ho,⟨u,hu⟩,good⟩ := bit_region hf j
    refine ⟨b,?_⟩
    by_contra bad
    have m := (measurableSet_eq_fun ((measurable_pi_apply j).comp hf)
      (measurable_const (a := b))).compl
    obtain ⟨V,hv,⟨v,hv'⟩,_,wrong⟩ := localize m.baireMeasurableSet isOpen_univ
      (by simpa using bad)
    let t := plus u v
    let r := Prod.map (id : Oracle → Oracle) (fun y => plus y t)
    let s := fun z : Oracle × Oracle => plus z.1 z.2
    have cr : Continuous r := continuous_id.prodMap (continuous_plus_const_right t)
    have op : IsOpenMap r := IsOpenMap.id.prodMap (open_add t)
    have a := tendsto_residual_of_isOpenMap continuous_plus open_sum
    have d := tendsto_residual_of_isOpenMap cr op
    have non : (s ⁻¹' U ∩ (s ∘ r) ⁻¹' V).Nonempty := by
      refine ⟨(zero,u),?_,?_⟩
      · change plus zero u ∈ U
        rwa [plus_comm,plus_zero]
      · change plus zero (plus u (plus u v)) ∈ V
        rwa [plus_cancel,plus_comm,plus_zero]
    obtain ⟨z,⟨h₁,h₂⟩,hz,hz'⟩ := hit ((h.and (a.eventually good)).and
      (d.eventually (h.and (a.eventually wrong))))
      ((ho.preimage continuous_plus).inter (hv.preimage (continuous_plus.comp cr))) non
    have same : f (s (r z)) = f (s z) := hz'.1.trans hz.1.symm
    exact hz'.2 h₂ ((congrFun same j).trans (hz.2 h₁))
  choose c hc using each
  exact ⟨c,(eventually_countable_forall.mpr hc).mono fun _ hx => funext hx⟩

structure Lift (π : Degree ≃o Degree) where
  F : Oracle → Oracle
  meas : Measurable F
  rep : Represents π F
  L : Oracle → Oracle
  delta : ∀ h, ∀ᶠ x in residual Oracle, diff F h x = L h

theorem lift_exists (π : Degree ≃o Degree) : Nonempty (Lift π) := by
  obtain ⟨F,P,Q,hf,rep,e,h⟩ := sum_rectangle π
  have d (v : Oracle) : ∃ c, ∀ᶠ x in residual Oracle, diff F v x = c := by
    obtain ⟨D,hD⟩ := diff_independent h v
    exact generic_constant (continuous_plus.measurable.comp
      ((hf.comp (continuous_plus_const_right v).measurable).prodMk hf)) hD
  choose L hL using d
  exact ⟨⟨F,hf,rep,L,hL⟩⟩

end Lin
