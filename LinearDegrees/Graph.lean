module
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Tactic.Abel

/-! Graph calculus for Section 1. The sign convention works over any ring,
including the operator ring for ternary sequences. -/
@[expose] public section
namespace Lin.ModuleGraph

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
variable {A B S : Submodule R M}

def graph (f : A →ₗ[R] S) : Submodule R M where
  carrier := {x | ∃ a : A, (a : M) - (f a : M) = x}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a+b, by simp; abel⟩
  smul_mem' := by
    rintro r _ ⟨a,rfl⟩
    exact ⟨r • a, by simp [smul_sub]⟩

def IsGraph (A S F : Submodule R M) : Prop :=
  F ⊔ S = A ⊔ S ∧ Disjoint F S

theorem graph_spec (h : Disjoint A S) (f : A →ₗ[R] S) : IsGraph A S (graph f) := by
  constructor
  · apply le_antisymm
    · apply sup_le _ le_sup_right
      rintro _ ⟨a,rfl⟩
      exact Submodule.sub_mem_sup a.property (f a).property
    · apply sup_le _ le_sup_right
      intro x hx
      let a : A := ⟨x,hx⟩
      exact Submodule.mem_sup.mpr ⟨_, ⟨a,rfl⟩,_,(f a).property,sub_add_cancel _ _⟩
  · rw [Submodule.disjoint_def]
    rintro _ ⟨a,rfl⟩ ha
    have e : (a : M) = 0 := Submodule.disjoint_def.mp h _ a.property
      (by simpa using S.add_mem ha (f a).property)
    have az : a = 0 := Subtype.ext e
    simp [az]

theorem exists_graph {F : Submodule R M} (h : IsGraph A S F) :
    ∃ f : A →ₗ[R] S, F = graph f := by
  have ex (a : A) : ∃ s : S, (a : M) - (s : M) ∈ F := by
    have ha : (a : M) ∈ F ⊔ S := by rw [h.1]; exact Submodule.mem_sup_left a.property
    obtain ⟨x,hx,y,hy,e⟩ := Submodule.mem_sup.mp ha
    exact ⟨⟨y,hy⟩,by change (a : M) - y ∈ F; rw [← e,add_sub_cancel_right]; exact hx⟩
  choose g hg using ex
  have uniq (a : A) (s : S) (hs : (a : M) - (s : M) ∈ F) : g a = s := by
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply Submodule.disjoint_def.mp h.2
    · simpa using F.sub_mem hs (hg a)
    · exact S.sub_mem (g a).property s.property
  let f : A →ₗ[R] S := {
    toFun := g
    map_add' := by
      intro a b
      apply uniq
      change ((a : M) + b) - ((g a : M) + g b) ∈ F
      rw [add_sub_add_comm]
      exact F.add_mem (hg a) (hg b)
    map_smul' := by
      intro r a
      apply uniq
      change r • (a : M) - r • (g a : M) ∈ F
      rw [← smul_sub]
      exact F.smul_mem _ (hg a) }
  refine ⟨f, le_antisymm ?_ ?_⟩
  · intro x hx
    have hx' : x ∈ A ⊔ S := by rw [← h.1]; exact Submodule.mem_sup_left hx
    obtain ⟨a,ha,s,hs,rfl⟩ := Submodule.mem_sup.mp hx'
    have u := uniq ⟨a,ha⟩ ⟨-s,S.neg_mem hs⟩ (by simpa using hx)
    exact ⟨⟨a,ha⟩, by change a - (g ⟨a,ha⟩ : M) = _; rw [u]; simp⟩
  · rintro _ ⟨a,rfl⟩
    exact hg a

theorem compose (h : Disjoint A (B ⊔ S)) (d : B →ₗ[R] A) (f : A →ₗ[R] S) :
    graph (f.comp d) = (graph d ⊔ graph f) ⊓ (B ⊔ S) := by
  apply le_antisymm
  · rintro _ ⟨b,rfl⟩
    exact ⟨Submodule.mem_sup.mpr ⟨_,⟨b,rfl⟩,_,⟨d b,rfl⟩,sub_add_sub_cancel _ _ _⟩,
      Submodule.sub_mem_sup b.property (f (d b)).property⟩
  · intro x hx
    obtain ⟨u,⟨b,rfl⟩,v,⟨a,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx.1
    have e : a = d b := by
      apply Subtype.ext
      apply sub_eq_zero.mp
      apply Submodule.disjoint_def.mp h _ (A.sub_mem a.property (d b).property)
      have t := (B ⊔ S).sub_mem hx.2 (Submodule.sub_mem_sup b.property (f a).property)
      convert t using 1
      abel
    subst a
    exact ⟨b,(sub_add_sub_cancel _ _ _).symm⟩

end Lin.ModuleGraph
