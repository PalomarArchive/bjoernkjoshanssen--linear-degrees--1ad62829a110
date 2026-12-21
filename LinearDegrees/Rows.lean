module
public import LinearDegrees.Shift

/-! Extract effective correction rows from the finitely many exceptional
columns. No effective enumeration of the rows of the lift is assumed. -/
@[expose] public section
namespace Lin

def unit (n : ℕ) : Oracle := fun i => decide (i = n)
theorem unit_comp (n : ℕ) : Computable (unit n) :=
  Primrec.eq.decide.to_comp.comp Computable.id (Computable.const _)

def applyRows (q : ℕ → List ℕ) (x : Oracle) : Oracle := fun i => parity x (q i)

theorem rows_add (q : ℕ → List ℕ) (x y : Oracle) :
    applyRows q (plus x y) = plus (applyRows q x) (applyRows q y) :=
  funext fun _ => parity_xor x y _

theorem rows_comp {q : ℕ → List ℕ} (hq : Computable q) {x : Oracle} (hx : Computable x) :
    Computable (applyRows q x) := (parity_comp hx).comp hq

def Short (l : List ℕ) (m : ℕ) := ∀ i ∈ l, i < m

theorem bounded_rows (m : ℕ) (f : Oracle → Oracle)
    (add : ∀ x y, f (plus x y) = plus (f x) (f y))
    (eff : ∀ x, Computable x → Computable (f x))
    (bound : ∀ x, Vanish m x → f x = zero) :
    ∃ q, Computable q ∧ (∀ i, Short (q i) m) ∧ ∀ x, f x = applyRows q x := by
  induction m generalizing f with
  | zero =>
    refine ⟨fun _ : ℕ => [],Computable.const _,fun i j h => by simp at h,?_⟩
    exact fun x => bound x (fun _ h => by omega)
  | succ m ih =>
    let v := f (unit m)
    let part := fun x : Oracle => fun i => cond (x m) (v i) false
    let g := fun x => plus (f x) (part x)
    have ha (x y) : g (plus x y) = plus (g x) (g y) := by
      unfold g
      rw [add]
      funext i
      simp only [plus,part]
      cases f x i <;> cases f y i <;> cases x m <;> cases y m <;> cases v i <;> rfl
    have cv : Computable v := eff _ (unit_comp _)
    have hc (x) (hx : Computable x) : Computable (g x) :=
      xor_comp (eff x hx) (Computable.cond (Computable.const (x m)) cv (Computable.const false))
    have hb (x) (h : Vanish m x) : g x = zero := by
      cases e : x m with
      | false =>
        have b : Vanish (m+1) x := by
          intro i hi
          by_cases he : i = m
          · exact he ▸ e
          · exact h _ (by omega)
        funext i; simp [g,bound x b,plus,part,e,zero]
      | true =>
        have b : Vanish (m+1) (plus x (unit m)) := by
          intro i hi
          by_cases he : i = m
          · simp [plus,unit,he,e]
          · simp [plus,unit,he,h i (by omega)]
        have t := bound _ b
        rw [add] at t
        simpa [g,part,e,v] using t
    obtain ⟨q,hq,short,eq⟩ := ih g ha hc hb
    refine ⟨_,Computable.cond cv (Computable.list_cons.comp (Computable.const m) hq) hq,?_,?_⟩
    · intro i j hj
      cases e : v i <;> simp [e] at hj
      · exact Nat.lt_succ_of_lt (short i j hj)
      · rcases hj with rfl | h
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (short i j h)
    · intro x
      funext i
      have t : Bool.xor (f x i) (part x i) = parity x (q i) := congrFun (eq x) i
      simp only [applyRows]
      cases hv : v i <;> cases hx : x m <;> simp [part,hv,hx,parity] at t ⊢ <;> simp [← t]

namespace Lift
variable {π : Degree ≃o Degree} (r : Lift π)

theorem recurrence : ∃ (q c : ℕ → List ℕ) (m : ℕ), Computable q ∧ Computable c ∧
    (∀ i, Short (c i) m) ∧
    ∀ x, r.L (tail x) = plus (applyRows q (r.L x)) (applyRows c x) := by
  obtain ⟨q,m,hq,he⟩ := r.shift
  let f := fun x => plus (r.L (tail x)) (applyRows q (r.L x))
  have ha (x y) : f (plus x y) = plus (f x) (f y) := by
    unfold f
    rw [show tail (plus x y) = plus (tail x) (tail y) from rfl,r.add,r.add,rows_add]
    rw [← plus_assoc,plus_swap (r.L (tail x)) (r.L (tail y)) (applyRows q (r.L x)),plus_assoc (plus _ _)]
  have hc (x) (hx : Computable x) : Computable (f x) :=
    xor_comp (r.computable (tail_affine.apply_comp hx)) (rows_comp hq (r.computable hx))
  have hb (x) (h : Vanish m x) : f x = zero := by
    unfold f
    rw [show r.L (tail x) = applyRows q (r.L x) from funext (he x h),plus_self]
  obtain ⟨c,hc',short,eq⟩ := bounded_rows m f ha hc hb
  refine ⟨q,c,m,hq,hc',short,fun x => ?_⟩
  rw [← eq]
  unfold f
  rw [plus_comm, cancel_plus]

theorem pivot (m : ℕ) : ∃ j r₀ l, m ≤ r₀ ∧ Short l r₀ ∧
    ∀ x, r.L x j = Bool.xor (x r₀) (parity x l) := by
  classical
  let x := patch m zero marker
  have hx : Vanish m x := fun i hi => by simp [x,patch,zero,hi]
  have ne : r.L x ≠ zero := by
    intro e
    have c := is_comp.mpr (r.kernel e)
    rw [show deg x = deg marker from patch_deg _ _ _] at c
    exact inseparable _ (is_comp.mp c) (fun _ _ _ => rfl)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
  let P := fun k => ∀ y, Vanish k y → r.L y j = false
  have ex : ∃ k, P k := r.finite_row j
  have b : P (Nat.find ex) := Nat.find_spec ex
  have gt : m < Nat.find ex := by
    by_contra! k
    exact hj (b x fun i hi => hx i (hi.trans_le k))
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find ex ≠ 0 by omega)
  rw [hk] at gt b
  let F := fun y : Oracle => fun _ : ℕ => r.L y j
  obtain ⟨q,_,_,eq⟩ := bounded_rows (k+1) F
    (fun a b => by funext i; simp only [F,r.add,plus])
    (fun y _ => Computable.const _) (fun y hy => funext fun _ => b y hy)
  let l := normalize (q 0)
  have norm : ∀ y, r.L y j = parity y l :=
    fun y => (congrFun (eq y) 0).trans ((normal _).2 y).symm
  have short : Short l (k+1) := by
    intro i hi
    by_contra! bad
    have h := sensitive (normal (q 0)).1 hi (x := unit i) (y := zero)
      (fun t ht => by simp [unit,ht,zero]) (by simp [unit,zero])
    rw [← norm,← norm,b _ (fun t ht => by simp [unit,show t ≠ i by omega]),
      b zero (fun _ _ => rfl)] at h
    contradiction
  have mem : k ∈ l := by
    by_contra nh
    apply Nat.find_min ex (show k < Nat.find ex by omega)
    intro y hy
    rw [norm,parity_eq (y := zero) (fun i hi => hy i (by
      have := short i hi; have : i ≠ k := by rintro rfl; contradiction
      omega)),← norm]
    exact b _ fun _ _ => rfl
  refine ⟨j,k,l.erase k,by omega,?_,fun y => (norm y).trans (parity_perm (List.perm_cons_erase mem) y)⟩
  intro i hi
  have lt := short i (List.mem_of_mem_erase hi)
  have hne : i ≠ k := fun h => (normal (q 0)).1.not_mem_erase (h ▸ hi)
  omega

end Lift
end Lin
