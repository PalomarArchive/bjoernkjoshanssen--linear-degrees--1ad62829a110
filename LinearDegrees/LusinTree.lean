module
public import LinearDegrees.LusinSplit

/-! A binary tree of simultaneous refinements. Each level fixes one
additional coordinate of the witnesses and a separating output bit. -/
@[expose] public section
namespace Lin.Lusin
open Set Filter Topology MeasureTheory
variable {p q : W → Oracle}

structure Level (p q : W → Oracle) (n : ℕ) where
  S : Node n → Set W
  closed : ∀ i, IsClosed (S i)
  large : Large p q S ∅

def parent {n : ℕ} (i : Node (n+1)) : Node n := fun j => i j.castSucc

def Child {n : ℕ} (a : Level p q n) (b : Level p q (n+1)) : Prop :=
  (∀ i, b.S i ⊆ a.S (parent i)) ∧
  (∀ i u v, u ∈ b.S i → v ∈ b.S i → u n = v n) ∧
  ∀ i j, parent i = parent j → i (Fin.last n) ≠ j (Fin.last n) →
    ∀ u ∈ b.S i, ∀ v ∈ b.S j, q u ≠ q v

theorem child_exists (hp : Continuous p) (hq : Continuous q) {n : ℕ} (a : Level p q n) :
    ∃ b, Child a b := by
  classical
  have split : ∀ J : Finset (Node n), Large p q a.S J := by
    intro J
    induction J using Finset.induction_on with
    | empty => exact a.large
    | insert j _ _ ih => exact split_one hp hq a.closed ih j
  let C := (Node n → ℕ) × (Node (n+1) → ℕ)
  let T := fun (c : C) (i : Node (n+1)) =>
    {u : W | u ∈ a.S (parent i) ∧ u n = c.2 i ∧ q u (c.1 (parent i)) = i (Fin.last n)}
  have good : ∃ c, Large p q (T c) ∅ := by
    by_contra! bad
    unfold Large at bad
    push Not at bad
    choose D hd fail using bad
    obtain ⟨x,w,h⟩ := split Finset.univ _ (countable_iUnion hd)
    have sep (i : Node n) : ∃ k, q (w i false) k ≠ q (w i true) k :=
      Function.ne_iff.mp (h.2 ⟨i,Finset.mem_univ _⟩)
    choose k hk using sep
    have hit (i : Node (n+1)) : ∃ b, q (w (parent i) b) (k (parent i)) = i (Fin.last n) := by
      have ne := hk (parent i)
      cases e : i (Fin.last n) <;> cases h₀ : q (w (parent i) false) (k (parent i)) <;>
        cases h₁ : q (w (parent i) true) (k (parent i)) <;> simp_all only [ne_eq,not_true_eq_false]
        <;> first | exact ⟨false,h₀⟩ | exact ⟨true,h₁⟩
    choose bit hbit using hit
    let y := fun i => w (parent i) (bit i)
    let c : C := (k,fun i => y i n)
    have h' := h.shrink (subset_iUnion D c)
    apply fail c x (fun i _ => y i)
    refine ⟨fun i _ => ⟨⟨(h'.1 _ _).1,rfl,hbit i⟩,(h'.1 _ _).2⟩,?_⟩
    rintro ⟨i,hi⟩
    simp at hi
  obtain ⟨c,hc⟩ := good
  have closed (i) : IsClosed (T c i) :=
    (a.closed _).inter ((isClosed_eq (continuous_apply n) continuous_const).inter
      (isClosed_eq ((continuous_apply _).comp hq) continuous_const))
  refine ⟨⟨T c,closed,hc⟩,fun _ _ h => h.1,fun _ _ _ h k => h.2.1.trans k.2.1.symm,?_⟩
  intro i j e ne u hu v hv eq
  apply ne
  rw [← hu.2.2,← hv.2.2,eq,e]

def node (x : Oracle) (n : ℕ) : Node n := fun i => x i.val

theorem common_fiber (hp : Continuous p) (hq : Continuous q)
    (root : Level p q 0) : ∃ x, ∃ g : Oracle → W,
      (∀ z, p (g z) = x) ∧ Function.Injective (q ∘ g) := by
  classical
  choose next step using fun n (a : Level p q n) => child_exists hp hq a
  let L := fun n => Nat.rec (motive := Level p q) root next n
  have rel (n) : Child (L n) (L (n+1)) := step n (L n)
  choose x w hw using fun n => (L n).large ∅ Set.countable_empty
  let u := fun z n => w n (node z n) false
  have mem (z : Oracle) (m n : ℕ) (h : m ≤ n) : u z n ∈ (L m).S (node z m) := by
    induction n, h using Nat.le_induction with
    | base => exact ((hw _).1 _ _).1
    | succ n hn _ =>
      have sub : ∀ k ≥ m, (L k).S (node z k) ⊆ (L m).S (node z m) := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => exact Subset.rfl
        | succ k _ ih => exact Subset.trans ((rel k).1 (node z (k+1))) ih
      exact sub _ (Nat.le_succ_of_le hn) ((hw _).1 _ _).1
  let g : Oracle → W := fun z m => u z (m+1) m
  have lim (z) : Tendsto (u z) atTop (𝓝 (g z)) := by
    refine tendsto_pi_nhds.mpr fun m => tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_ge_atTop (m+1)] with n hn
    exact (rel m).2.1 _ _ (u z (m+1)) (mem z _ _ hn) (mem z _ _ le_rfl)
  have same (z) : Tendsto x atTop (𝓝 (p (g z))) := by
    have e : p ∘ u z = x := funext fun n => ((hw n).1 _ _).2.1
    rw [← e]
    exact (hp.tendsto _).comp (lim z)
  have path (z n) : g z ∈ (L n).S (node z n) :=
    ((L n).closed _).mem_of_tendsto (lim z) ((eventually_ge_atTop n).mono fun _ h => mem z _ _ h)
  refine ⟨_,g,fun z => tendsto_nhds_unique (same z) (same (fun _ => false)),?_⟩
  intro z y e
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_contra ne
    have par : parent (node z (n+1)) = parent (node y (n+1)) := funext fun i => ih _ i.isLt
    exact (rel n).2.2 _ _ par ne _ (path z _) _ (path y _) e

end Lin.Lusin
