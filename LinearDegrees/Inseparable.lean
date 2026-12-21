module
public import LinearDegrees.Operations

/-! A computably inseparable pair using bounded diagonal evaluation.
A stage is allowed to report no result, so no search for the next
enumeration event is needed in the two operators. -/
@[expose] public section
namespace Lin
open Nat.Partrec Nat.Partrec.Code Denumerable Encodable

def probe (s : ℕ) : Option ℕ :=
  evaln s.unpair.2 (ofNat Code s.unpair.1) s.unpair.1

theorem probe_comp : Computable probe :=
  primrec_evaln.to_comp.comp (((Computable.snd.comp Computable.unpair).pair
    ((Computable.ofNat Code).comp (Computable.fst.comp Computable.unpair))).pair
    (Computable.fst.comp Computable.unpair))

noncomputable def marker : Oracle := by
  classical
  exact fun n => decide (0 ∈ eval (ofNat Code n) n)

theorem marker_spec {s v : ℕ} (hv : v ∈ probe s) :
    marker s.unpair.1 = decide (v = 0) := by
  classical
  have h : v ∈ eval (ofNat Code s.unpair.1) s.unpair.1 := evaln_sound hv
  have eq : (0 ∈ eval (ofNat Code s.unpair.1) s.unpair.1) ↔ v = 0 :=
    ⟨fun e => Part.mem_unique h e, fun e => e ▸ h⟩
  simp [marker,eq]

/-- No computable set agrees with the marker on every observed position. -/
theorem inseparable (y : Oracle) (hy : Computable y)
    (agree : ∀ s v, v ∈ probe s → y s.unpair.1 = marker s.unpair.1) : False := by
  let f := fun n => cond (y n) 1 (0 : ℕ)
  have hf : Computable f := Computable.cond hy (Computable.const _) (Computable.const _)
  obtain ⟨c, hc⟩ := exists_code.mp (Partrec.nat_iff.mp hf.partrec)
  let n := encode c
  have mem : f n ∈ eval (ofNat Code n) n := by
    rw [show ofNat Code n = c from ofNat_encode _, hc]
    exact Part.mem_some _
  obtain ⟨k, hk⟩ := evaln_complete.mp mem
  have hv : f n ∈ probe (Nat.pair n k) := by simpa [probe] using hk
  have e := (agree _ _ hv).trans (marker_spec hv)
  simp only [Nat.unpair_pair, f] at e
  cases h : y n <;> simp [h] at e

def column (g : Oracle) (n : ℕ) : Oracle := fun t => g (Nat.pair n t)

def observe (g : Oracle) : Oracle := fun i =>
  cond (probe i.unpair.2).isSome (column g i.unpair.1 i.unpair.2.unpair.1) false

def predict (x : Oracle) : Oracle := fun i =>
  cond (decide (probe i.unpair.2 = some 0)) (x i.unpair.1) false

theorem wire {q : ℕ → ℕ} {b : Oracle} (hq : Computable q) (hb : Computable b) :
    Affine fun x i => cond (b i) (x (q i)) false := by
  refine ⟨_,_,Computable.cond hb (Computable.list_cons.comp hq (Computable.const []))
    (Computable.const []), Computable.const false, ?_⟩
  intro x i
  dsimp only
  cases b i <;> simp [parity]

theorem observe_affine : Affine observe := by
  apply wire
    (q := fun i => Nat.pair i.unpair.1 i.unpair.2.unpair.1)
  · exact Primrec₂.natPair.to_comp.comp (Computable.fst.comp Computable.unpair)
      (Computable.fst.comp (Computable.unpair.comp (Computable.snd.comp Computable.unpair)))
  · exact Primrec.option_isSome.to_comp.comp
      (probe_comp.comp (Computable.snd.comp Computable.unpair))

theorem predict_affine : Affine predict :=
  wire (Computable.fst.comp Computable.unpair)
    (Primrec.eq.decide.to_comp.comp
      (probe_comp.comp (Computable.snd.comp Computable.unpair)) (Computable.const (some 0)))

noncomputable def array (x : Oracle) : Oracle := fun i =>
  cond (x i.unpair.1) (marker i.unpair.2) false

theorem observe_array (x : Oracle) : observe (array x) = predict x := by
  funext i
  unfold observe predict column array
  simp only [Nat.unpair_pair]
  cases e : probe i.unpair.2 with
  | none => simp
  | some v =>
    rw [marker_spec (s := i.unpair.2) (v := v) e]
    cases x i.unpair.1 <;> by_cases h : v = 0 <;> simp [h]

end Lin
