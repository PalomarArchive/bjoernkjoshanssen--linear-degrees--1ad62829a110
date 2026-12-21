module
public import LinearDegrees.Normalize

/-! If every query beyond a fixed column bound has an enumeration
witness, the output on the masked array reduces to the two factors. -/
@[expose] public section
namespace Lin

def Seen (t : ℕ) := ∃ k v, v ∈ probe (Nat.pair t k)

theorem restricted_marker {b : Oracle} {t : ℕ → ℕ} (hb : Computable b) (ht : Computable t)
    (hs : ∀ i, b i = true → Seen (t i)) :
    Computable fun i => cond (b i) (marker (t i)) false := by
  let p := fun i k => cond (b i) (probe (Nat.pair (t i) k)) (some 1)
  have hp : Computable₂ p := (Computable.cond (hb.comp Computable.fst)
    (probe_comp.comp (Primrec₂.natPair.to_comp.comp (ht.comp Computable.fst) Computable.snd))
    (Computable.const (some 1))).to₂
  have dom (i : ℕ) : (Nat.rfindOpt (p i)).Dom := by
    rw [Nat.rfindOpt_dom]
    cases e : b i with
    | false => exact ⟨0,1,by simp [p,e]⟩
    | true => simpa [p,e,Seen] using hs i e
  have cc : Computable fun i => (Nat.rfindOpt (p i)).get (dom i) :=
    (Partrec.rfindOpt hp).of_eq_tot fun i => Part.get_mem _
  apply (Primrec.eq.decide.to_comp.comp cc (Computable.const 0)).of_eq
  intro i
  obtain ⟨k,hk⟩ := Nat.rfindOpt_spec (Part.get_mem (dom i))
  cases e : b i with
  | false =>
    have he : (Nat.rfindOpt (p i)).get (dom i) = 1 := by
      have eq := Option.mem_def.mp hk
      rw [show p i k = some 1 by simp [p,e]] at eq
      exact (Option.some.inj eq).symm
    simp [he]
  | true =>
    have hm := marker_spec (s := Nat.pair (t i) k) (v := (Nat.rfindOpt (p i)).get (dom i))
      (by simpa only [p,e,Bool.cond_true] using hk)
    simpa [e] using hm.symm

def tagged (q : ℕ → List ℕ) (i : ℕ) : List ℕ := (q i).map (Nat.pair i)

theorem tagged_comp {q : ℕ → List ℕ} (hq : Computable q) : Computable (tagged q) := by
  have p : Primrec (fun z : ℕ × List ℕ => z.2.map (Nat.pair z.1)) :=
    Primrec.list_map Primrec.snd
      (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  exact p.to_comp.comp (Computable.id.pair hq)

theorem parity_tag {x y : Oracle} {i : ℕ} {l : List ℕ}
    (e : ∀ j ∈ l, y (Nat.pair i j) = x j) :
    parity y (l.map (Nat.pair i)) = parity x l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons,parity,e a (by simp),ih (fun j hj => e j (by simp [hj]))]

theorem masked_reduction {q : ℕ → List ℕ} (hq : Computable q) (x : Oracle) (k : ℕ)
    (seen : ∀ i j, j ∈ q i → k ≤ j.unpair.1 → Seen j.unpair.2) :
    deg (fun i => parity (array x) (q i)) ≤ deg x ⊔ deg marker := by
  let n := fun r : ℕ => r.unpair.2.unpair.1
  let t := fun r : ℕ => r.unpair.2.unpair.2
  let b := fun r : ℕ => decide (r.unpair.2 ∈ q r.unpair.1 ∧ k ≤ n r)
  have u := Computable.unpair.comp (Computable.snd.comp Computable.unpair)
  have cn : Computable n := Computable.fst.comp u
  have ct : Computable t := Computable.snd.comp u
  have cb : Computable b := by
    apply ((Primrec.dom_bool₂ Bool.and).to_comp.comp
      (mem_prim.decide.to_comp.comp (hq.comp (Computable.fst.comp Computable.unpair))
        (Computable.snd.comp Computable.unpair))
      (Primrec.nat_le.decide.to_comp.comp (Computable.const k) cn)).of_eq
    intro r; simp [b]
  have h := restricted_marker cb ct (fun r hr => by
    obtain ⟨a,d⟩ := of_decide_eq_true hr
    exact seen _ _ a d)
  let y := plus (fun r => cond (cond (b r) (marker (t r)) false) (x (n r)) false)
    (fun r => cond (patch k x zero (n r)) (marker (t r)) false)
  have hy : deg y ≤ deg x ⊔ deg marker :=
    deg_plus (((wire cn h).le x).trans le_sup_left)
      (((wire ct ((computable_patch x k).comp cn)).le marker).trans le_sup_right)
  have eq : (fun i => parity (array x) (q i)) = fun i => parity y (tagged q i) := by
    funext i
    apply (parity_tag (i := i) (l := q i) (x := array x) (y := y) ?_).symm
    intro j hj
    simp only [y,plus,b,n,t,Nat.unpair_pair,array,patch,zero]
    by_cases hlt : j.unpair.1 < k
    · simp [hj,hlt,Nat.not_le.mpr hlt]
    · simp [hj,hlt,Nat.le_of_not_lt hlt]
      cases x j.unpair.1 <;> cases marker j.unpair.2 <;> rfl
  rw [eq]
  have a : Affine (fun z i => parity z (tagged q i)) :=
    ⟨_,_,tagged_comp hq,Computable.const false,fun _ _ => by simp⟩
  exact (a.le y).trans hy

end Lin
