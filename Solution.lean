module

public import LinearDegrees
public import Mathlib.SetTheory.Cardinal.Defs

/-! The affine quotient realizes the independent parity specification. -/

@[expose] public section
set_option autoImplicit false

namespace Lin.Palomar

/-- Each finite row is given in full, with no common length bound.
Repeated indices cancel in pairs. The constant bit is computable. -/
def LinearReduces (X Y : ℕ → Bool) : Prop :=
  ∃ (q : ℕ → List ℕ) (c : ℕ → Bool), Computable q ∧ Computable c ∧
    ∀ n, X n = Bool.xor (((q n).map Y).foldr Bool.xor false) (c n)

/-- Surjectivity includes all degrees. Antisymmetry identifies exactly
the pairs of oracles mutually reducible by binary linear reductions. -/
def Presents {D : Type*} [PartialOrder D] (d : (ℕ → Bool) → D) : Prop :=
  Function.Surjective d ∧ ∀ X Y, d X ≤ d Y ↔ LinearReduces X Y

theorem parity_eq (Y : ℕ → Bool) (l : List ℕ) :
    parity Y l = (l.map Y).foldr Bool.xor false := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [parity, List.map_cons, List.foldr_cons, ih]

theorem canonical : Presents deg := by
  refine ⟨Quotient.exists_rep, fun X Y => ?_⟩
  rw [deg_le]
  constructor
  · rintro ⟨f, ⟨q, c, hq, hc, hf⟩, rfl⟩
    refine ⟨q, c, hq, hc, fun n => ?_⟩
    rw [hf, parity_eq]
  · rintro ⟨q, c, hq, hc, h⟩
    refine ⟨fun Z n => Bool.xor (parity Z (q n)) (c n),
      ⟨q, c, hq, hc, fun _ _ => rfl⟩, ?_⟩
    funext n
    exact (congrArg (fun b => Bool.xor b (c n)) (parity_eq Y (q n))).trans (h n).symm

/-- The degree order exists. -/
theorem exists_presentation :
    ∃ (D : Type) (ord : PartialOrder D) (d : (ℕ → Bool) → D), @Presents D ord d := by
  exact ⟨Degree, inferInstance, deg, canonical⟩

/-- Every order automorphism is the identity, so the automorphism group
has cardinality one. No regularity of the automorphism is assumed. -/
theorem rigidity {D : Type*} [PartialOrder D] (d : (ℕ → Bool) → D) (hd : Presents d) :
    (∀ π : D ≃o D, π = OrderIso.refl D) ∧ Cardinal.mk (D ≃o D) = 1 := by
  choose rep hr using hd.1
  let e : D → Degree := fun a => deg (rep a)
  have cmp (a b : D) : e a ≤ e b ↔ a ≤ b := by
    unfold e
    rw [canonical.2, ← hd.2, hr, hr]
  have inj : Function.Injective e := fun a b h =>
    le_antisymm ((cmp a b).mp h.le) ((cmp b a).mp h.ge)
  have surj : Function.Surjective e := by
    intro a
    obtain ⟨X, rfl⟩ := canonical.1 a
    refine ⟨d X, le_antisymm ?_ ?_⟩ <;> unfold e <;> rw [canonical.2, ← hd.2, hr]
  let E : D ≃o Degree := ⟨Equiv.ofBijective e ⟨inj, surj⟩, cmp _ _⟩
  have fixed (π : D ≃o D) : π = OrderIso.refl D := by
    ext a
    apply E.injective
    have h := DFunLike.congr_fun (Lin.rigidity ((E.symm.trans π).trans E)) (E a)
    simpa using h
  let _ : Subsingleton (D ≃o D) := ⟨fun π σ => (fixed π).trans (fixed σ).symm⟩
  let _ : Nonempty (D ≃o D) := ⟨OrderIso.refl D⟩
  exact ⟨fixed, Cardinal.mk_eq_one _⟩

end Lin.Palomar
