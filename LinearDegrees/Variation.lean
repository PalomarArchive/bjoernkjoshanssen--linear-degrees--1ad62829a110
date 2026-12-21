module
public import LinearDegrees.Search

/-! Vary at most one unseen position per column. This smaller product
already suffices to detect every essential query in a free column. -/
@[expose] public section
namespace Lin
open Filter LinRep

noncomputable def change (r t : ℕ) : Bool := by
  classical
  exact decide (¬ Seen t ∧ r = t+1)

theorem change_zero (t : ℕ) : change 0 t = false := by simp [change]

theorem change_comp (r : ℕ) : Computable (change r) := by
  apply (computable_patch (change r) r).of_eq
  intro i
  by_cases h : i < r
  · simp [patch,h]
  · simp [patch,h,change,show r ≠ i+1 by omega]

noncomputable def vary (x : Oracle) (v : ℕ → ℕ) : Oracle :=
  plus (array x) (fun j => change (v j.unpair.1) j.unpair.2)

theorem vary_continuous (x : Oracle) : Continuous (vary x) := by
  refine continuous_pi fun i => continuous_xor continuous_const ?_
  exact (show Continuous (fun r => change r i.unpair.2) from continuous_of_discreteTopology).comp
    (continuous_apply i.unpair.1)

theorem vary_reads (x : Oracle) (v : ℕ → ℕ) : Reads (vary x v) x := by
  intro n
  apply (change_comp (v n)).of_eq
  intro i
  simp [vary,plus,column,array,tag,Bool.xor_comm,Bool.xor_left_comm]

theorem vary_observe (x : Oracle) (v : ℕ → ℕ) : observe (vary x v) = predict x := by
  rw [← observe_array]
  funext i
  unfold observe
  cases h : probe i.unpair.2 with
  | none => rfl
  | some a =>
    have seen : Seen i.unpair.2.unpair.1 :=
      ⟨i.unpair.2.unpair.2,a,by simpa [Option.mem_def] using h⟩
    simp [column,vary,plus,change,seen]

def initial (k : ℕ) (v : ℕ → ℕ) := fun n => if n < k then v n else 0

theorem initial_comp (k : ℕ) (v : ℕ → ℕ) :
    Computable fun j : ℕ => change (initial k v j.unpair.1) j.unpair.2 := by
  induction k with
  | zero =>
    exact (Computable.const false).of_eq fun i => by simp [initial,change_zero]
  | succ k ih =>
    apply (Computable.cond (Primrec.eq.decide.to_comp.comp
      (Computable.fst.comp Computable.unpair) (Computable.const k))
      ((change_comp (v k)).comp (Computable.snd.comp Computable.unpair)) ih).of_eq
    intro i
    by_cases h : i.unpair.1 = k
    · simp [initial,h]
    · simp [initial,h,show (i.unpair.1 < k+1) = (i.unpair.1 < k) from propext (by omega)]

theorem fixed_output {x : Oracle} {v : ℕ → ℕ} {f} (hf : Affine f)
    {U : Set (ℕ → ℕ)} (ho : IsOpen U) (hv : v ∈ U)
    (fixed : ∀ w ∈ U, f (vary x w) = f (vary x v)) :
    deg (f (vary x v)) ≤ deg x ⊔ deg marker := by
  obtain ⟨I,u,hu,sub⟩ := isOpen_pi_iff.mp ho v hv
  let k := I.sup id + 1
  have inside : ∀ w, (∀ n < k, w n = v n) → w ∈ U := by
    intro w hw
    apply sub
    intro i hi
    rw [hw i (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))]
    exact (hu i hi).2
  let w := initial k v
  have hw : w ∈ U := inside w fun n hn => ite_eq_left hn
  obtain ⟨q,c,hq,hc,nd,eq⟩ := hf.normal_form
  have seen : ∀ i j, j ∈ q i → k ≤ j.unpair.1 → Seen j.unpair.2 := by
    intro i j hj hkj
    by_contra hn
    let w' := Function.update w j.unpair.1 (j.unpair.2+1)
    have hw' : w' ∈ U := by
      apply inside
      intro n h
      simp [w',Function.update_of_ne (show n ≠ j.unpair.1 by omega),w,initial,h]
    have same := congrFun ((fixed w hw).trans (fixed w' hw').symm) i
    rw [eq,eq] at same
    have diff : parity (vary x w) (q i) ≠ parity (vary x w') (q i) := by
      apply sensitive (nd i) hj
      · intro l hl
        by_cases he : l.unpair.1 = j.unpair.1
        · have ht : l.unpair.2 ≠ j.unpair.2 := by
            intro h
            exact hl (by rw [← Nat.pair_unpair l,he,h,Nat.pair_unpair])
          simp [vary,plus,w',w,initial,he,not_lt.mpr hkj,change,Ne.symm ht]
        · simp [vary,plus,w',Function.update_of_ne he]
      · simp [vary,plus,w',w,initial,not_lt.mpr hkj,change,hn]
    cases e : c i <;> simp [e,diff] at same
  have lower := masked_reduction hq x k seen
  rw [← fixed w hw,vary,hf.add]
  have h₁ : deg (f (array x)) ≤ deg x ⊔ deg marker := by
    rw [show f (array x) = plus (fun i => parity (array x) (q i)) c from funext (eq _)]
    exact deg_plus lower (computable_le hc _)
  exact deg_plus h₁ (deg_plus (computable_le (hf.apply_comp (initial_comp k v)) _)
    (computable_le (hf.apply_comp (Computable.const false)) _))

end Lin
