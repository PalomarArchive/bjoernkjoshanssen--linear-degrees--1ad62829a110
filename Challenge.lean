module

public import Mathlib.Computability.Partrec
public import Mathlib.Order.RelIso.Basic
public import Mathlib.SetTheory.Cardinal.Defs

/-!
# Rigidity of the binary linear degrees

An oracle is the characteristic function of a subset of the natural numbers.
We specify the full degree order by its comparison on representatives.
Existence prevents the rigidity statement from holding vacuously.
-/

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

/-- The degree order exists. -/
theorem exists_presentation :
    ∃ (D : Type) (ord : PartialOrder D) (d : (ℕ → Bool) → D), @Presents D ord d := by
  sorry

/-- Every order automorphism is the identity, so the automorphism group
has cardinality one. No regularity of the automorphism is assumed. -/
theorem rigidity {D : Type*} [PartialOrder D] (d : (ℕ → Bool) → D) (hd : Presents d) :
    (∀ π : D ≃o D, π = OrderIso.refl D) ∧ Cardinal.mk (D ≃o D) = 1 := by
  sorry

end Lin.Palomar
