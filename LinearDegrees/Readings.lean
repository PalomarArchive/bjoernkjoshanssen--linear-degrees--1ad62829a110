module
public import LinearDegrees.Inseparable

/-! Section 2. The global computable error and the separate column
errors have different quantifier orders. No uniformity of the latter
is used. -/
@[expose] public section
namespace Lin

noncomputable def tag (b : Bool) : Oracle := fun i => cond b (marker i) false

def Reads (g z : Oracle) : Prop :=
  ∀ n, Computable (plus (column g n) (tag (z n)))

theorem array_reads (x : Oracle) : Reads (array x) x := by
  intro n
  apply (Computable.const false).of_eq
  intro i
  simp [plus,column,array,tag]

theorem unique_reading {g g' z z' : Oracle} (h : Reads g z) (h' : Reads g' z')
    (e : observe g = observe g') : z = z' := by
  funext n
  by_contra hn
  apply inseparable _ (xor_comp (h n) (h' n))
  intro s v hv
  have eq := congrFun e (Nat.pair n s)
  simp [observe,Option.mem_def.mp hv] at eq
  dsimp only [plus,tag]
  rw [eq]
  generalize column g' n s.unpair.1 = a
  generalize marker s.unpair.1 = b
  cases a <;> cases b <;> cases e₀ : z n <;> cases e₁ : z' n <;> simp_all

def Reading (U : Degree) (z : Oracle) : Prop :=
  ∃ x g, deg x ≤ U ∧ Computable (plus (observe g) (predict x)) ∧ Reads g z

theorem self_reading (x : Oracle) : Reading (deg x) x := by
  refine ⟨x,array x,le_rfl,?_,array_reads x⟩
  apply (Computable.const false).of_eq
  intro i
  simp [plus,observe_array]

theorem reading_countable (U : Degree) : Countable {z // Reading U z} := by
  classical
  obtain ⟨u,rfl⟩ := (show Function.Surjective deg from Quotient.exists_rep) U
  let W := {z // Reading (deg u) z}
  have witnesses (z : W) : ∃ (f : {f // Affine f}) (c : {c : Oracle // Computable c})
      (g : Oracle), Reads g z.val ∧ observe g = plus c.val (predict (f.val u)) := by
    obtain ⟨x,g,hx,hc,hr⟩ := z.property
    obtain ⟨f,hf,rfl⟩ := deg_le.mp hx
    exact ⟨⟨f,hf⟩,⟨_,hc⟩,g,hr,(cancel_plus _ _).symm⟩
  choose f c g h e using witnesses
  let _ := countable_programs (β := Bool)
  let _ := Encodable.ofCountable {f // Affine f}
  let _ := Encodable.ofCountable {c : Oracle // Computable c}
  have inj : Function.Injective fun z : W => (f z,c z) := by
    intro i j hij
    obtain ⟨hf,hc⟩ := Prod.mk.inj hij
    apply Subtype.ext
    apply unique_reading (h i) (h j)
    rw [e i,e j,hf,hc]
  exact inj.countable

end Lin
