module
public import LinearDegrees.Basic

@[expose] public section
namespace Lin

def plus (x y : Oracle) : Oracle := fun i => Bool.xor (x i) (y i)
def join (x y : Oracle) : Oracle := fun i => cond i.bodd (y i.div2) (x i.div2)
def patch (k : ℕ) (x y : Oracle) : Oracle := fun i => if i < k then x i else y i

theorem plus_comm (x y : Oracle) : plus x y = plus y x := by
  funext i; simp [plus,Bool.xor_comm]

theorem cancel_plus (x y : Oracle) : plus (plus x y) y = x := by
  funext i; simp [plus]

theorem computable_patch (x : Oracle) (k : ℕ) : Computable (patch k x (fun _ => false)) := by
  induction k with
  | zero => exact (Computable.const false).of_eq fun i => by simp [patch]
  | succ k ih =>
    apply (Computable.cond (Primrec.eq.decide.to_comp.comp Computable.id
      (Computable.const k)) (Computable.const (x k)) ih).of_eq
    intro i
    by_cases e : i = k
    · subst i; simp [patch]
    · simp [patch,e,show (i < k+1) = (i < k) from propext (by omega)]

theorem Affine.le {f} (hf : Affine f) (x : Oracle) : deg (f x) ≤ deg x :=
  deg_le.mpr ⟨_,hf,rfl⟩

theorem Affine.apply_comp {f} (hf : Affine f) {x : Oracle} (hx : Computable x) :
    Computable (f x) := by
  obtain ⟨q,c,hq,hc,he⟩ := hf
  exact (xor_comp ((parity_comp hx).comp hq) hc).of_eq fun i => (he x i).symm

theorem Affine.sum {f g} (hf : Affine f) (hg : Affine g) :
    Affine fun x => plus (f x) (g x) := by
  obtain ⟨p,b,hp,hb,ef⟩ := hf
  obtain ⟨q,c,hq,hc,eg⟩ := hg
  refine ⟨_,_,Computable.list_append.comp hp hq,xor_comp hb hc,?_⟩
  intro x i
  simp only [plus,ef,eg,parity_append]
  cases parity x (p i) <;> cases parity x (q i) <;> cases b i <;> cases c i <;> rfl

theorem Affine.interleave {f g} (hf : Affine f) (hg : Affine g) :
    Affine fun x => join (f x) (g x) := by
  obtain ⟨p,b,hp,hb,ef⟩ := hf
  obtain ⟨q,c,hq,hc,eg⟩ := hg
  let joinRows (p q : ℕ → List ℕ) (i : ℕ) := cond i.bodd (q i.div2) (p i.div2)
  refine ⟨joinRows p q,join b c,?_,?_,?_⟩
  · exact Computable.cond Computable.nat_bodd (hq.comp Computable.nat_div2) (hp.comp Computable.nat_div2)
  · exact Computable.cond Computable.nat_bodd (hc.comp Computable.nat_div2) (hb.comp Computable.nat_div2)
  · intro x i; unfold join joinRows; cases e : i.bodd <;> simp [e,ef,eg]

theorem deg_plus {x y : Oracle} {a : Degree} (hx : deg x ≤ a) (hy : deg y ≤ a) :
    deg (plus x y) ≤ a := by
  induction a using Quotient.inductionOn with
  | _ z =>
    obtain ⟨f,hf,rfl⟩ := deg_le.mp hx
    obtain ⟨g,hg,rfl⟩ := deg_le.mp hy
    exact deg_le.mpr ⟨_,hf.sum hg,rfl⟩

theorem bit_comp (b : Bool) : Computable (Nat.bit b) := by
  cases b
  · exact (Primrec.nat_add.to_comp.comp Computable.id Computable.id).of_eq
      (fun n => by simp [Nat.bit,two_mul])
  · exact (Computable.succ.comp
      (Primrec.nat_add.to_comp.comp Computable.id Computable.id)).of_eq
      (fun n => by simp [Nat.bit,two_mul])

theorem left_le_join (x y : Oracle) : deg x ≤ deg (join x y) := by
  refine deg_le.mpr ⟨_, query (bit_comp false), ?_⟩
  funext i
  simp [join]

theorem right_le_join (x y : Oracle) : deg y ≤ deg (join x y) := by
  refine deg_le.mpr ⟨_, query (bit_comp true), ?_⟩
  funext i
  simp [join]

theorem join_le {x y : Oracle} {a : Degree} (hx : deg x ≤ a) (hy : deg y ≤ a) :
    deg (join x y) ≤ a := by
  induction a using Quotient.inductionOn with
  | _ z =>
    obtain ⟨f,hf,rfl⟩ := deg_le.mp hx
    obtain ⟨g,hg,rfl⟩ := deg_le.mp hy
    exact deg_le.mpr ⟨_,hf.interleave hg,rfl⟩

theorem countable_programs {β : Type} [Primcodable β] :
    Countable {f : ℕ → β // Computable f} := by
  let enc : {f : ℕ → β // Computable f} → {f : ℕ → ℕ // Computable f} :=
    fun f => ⟨_, Computable.encode_iff.mpr f.property⟩
  have hi : Function.Injective enc := by
    intro x y e
    apply Subtype.ext
    funext i
    exact Encodable.encode_injective (congrFun (congrArg Subtype.val e) i)
  exact hi.countable

instance : Countable {f // Affine f} := by
  let _ := countable_programs (β := List ℕ)
  let _ := countable_programs (β := Bool)
  let _ := Encodable.ofCountable {q : ℕ → List ℕ // Computable q}
  let _ := Encodable.ofCountable {c : Oracle // Computable c}
  let ev : {q : ℕ → List ℕ // Computable q} × {c : Oracle // Computable c} →
      {f // Affine f} := fun p =>
    ⟨fun x i => Bool.xor (parity x (p.1.val i)) (p.2.val i),
      _,_,p.1.property,p.2.property,fun _ _ => rfl⟩
  have he : Function.Surjective ev := by
    rintro ⟨f,q,c,hq,hc,ef⟩
    exact ⟨(⟨q,hq⟩,⟨c,hc⟩), Subtype.ext (funext fun x => funext fun i => (ef x i).symm)⟩
  exact he.countable
end Lin
