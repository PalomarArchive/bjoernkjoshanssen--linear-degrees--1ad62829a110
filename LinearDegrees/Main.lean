module
public import LinearDegrees.Decode

/-! Rigidity of the full order of binary linear degrees. -/
public section
namespace Lin

theorem extensive (π : Degree ≃o Degree) (a : Degree) : a ≤ π a := by
  obtain ⟨d⟩ := lift_exists π
  obtain ⟨t⟩ := d.triangle
  obtain ⟨x,rfl⟩ := LinRep.deg_surjective a
  let y := patch t.r zero x
  have hy : Vanish t.r y := fun i hi => by simp [y,patch,zero,hi]
  have h := (t.decode y hy).trans (d.upper y)
  simpa only [y,patch_deg] using h

/-- Every order automorphism of the binary linear degrees is the identity. -/
theorem rigidity (π : Degree ≃o Degree) : π = OrderIso.refl Degree := by
  apply OrderIso.ext
  funext a
  apply le_antisymm _ (extensive π a)
  simpa using extensive π.symm (π a)

end Lin
