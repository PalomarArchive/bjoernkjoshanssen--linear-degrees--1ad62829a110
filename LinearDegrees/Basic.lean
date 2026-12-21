module
public import Mathlib.Computability.PartrecCode
public import Mathlib.Order.RelIso.Basic

/-! Binary affine reductions. Lists encode entire rows, with repeated entries
canceling modulo two. Their lengths may grow without bound. -/
@[expose] public section
namespace Lin
local infixl:65 " ⊻ " => Bool.xor

abbrev Oracle := ℕ → Bool

theorem map_comp {β : Type} [Primcodable β] {f : ℕ → β} (hf : Computable f) :
    Computable (List.map f) := by
  let step := fun (l : List ℕ) (p : ℕ × List β) => p.2 ++ [f (l[p.1]?.getD 0)]
  have hs : Computable₂ step :=
    (Computable.list_concat.comp (Computable.snd.comp Computable.snd)
      (hf.comp ((Computable.list_getElem?.comp Computable.fst
        (Computable.fst.comp Computable.snd)).option_getD (Computable.const 0)))).to₂
  apply (Computable.nat_rec Computable.list_length (Computable.const []) hs).of_eq
  intro l
  suffices ∀ n ≤ l.length, Nat.rec (motive := fun _ => List β) []
      (fun i v => step l (i,v)) n = (l.take n).map f by
    simpa using this l.length le_rfl
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
    have h : n < l.length := hn
    change step l (n, Nat.rec (motive := fun _ => List β) [] (fun i v => step l (i,v)) n) = _
    rw [ih (by omega), List.take_succ_eq_append_getElem h]
    simp only [step,List.getElem?_eq_getElem h,Option.getD_some,List.map_append,List.map_cons,List.map_nil]

def parity (x : Oracle) : List ℕ → Bool
  | [] => false
  | i :: l => x i ⊻ parity x l

theorem parity_append (x : Oracle) (l k : List ℕ) :
    parity x (l ++ k) = parity x l ⊻ parity x k := by
  induction l with
  | nil => simp [parity]
  | cons i l ih => simp [parity, ih]

theorem parity_xor (x y : Oracle) (l : List ℕ) :
    parity (fun i => x i ⊻ y i) l = parity x l ⊻ parity y l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [parity,ih]
    cases x i <;> cases y i <;> cases parity x l <;> cases parity y l <;> rfl

theorem parity_flat (x : Oracle) (q : ℕ → List ℕ) (l : List ℕ) :
    parity x ((l.map q).flatten) = parity (fun i => parity x (q i)) l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [parity,parity_append,ih]

theorem parity_comp {x : Oracle} (hx : Computable x) : Computable (parity x) := by
  let xor := fun p : Bool × Bool => p.1 ⊻ p.2
  have h : Primrec xor := by
    exact Primrec.cond Primrec.fst ((Primrec.dom_bool (!·)).comp Primrec.snd) Primrec.snd |>.of_eq
      (fun p => by rcases p with ⟨a,b⟩; cases a <;> cases b <;> rfl)
  have hf : Primrec (fun l : List Bool => l.foldr Bool.xor false) :=
    Primrec.list_foldr Primrec.id (Primrec.const false) (h.comp Primrec.snd).to₂
  apply (hf.to_comp.comp (map_comp hx)).of_eq
  intro l
  induction l with
  | nil => rfl
  | cons i l ih => simp [parity,ih]

theorem xor_comp {α : Type} [Primcodable α] {x y : α → Bool}
    (hx : Computable x) (hy : Computable y) : Computable fun i => x i ⊻ y i := by
  apply (Computable.cond hx ((Primrec.dom_bool (!·)).to_comp.comp hy) hy).of_eq
  intro i
  cases x i <;> cases y i <;> rfl

def Affine (f : Oracle → Oracle) : Prop :=
  ∃ (q : ℕ → List ℕ) (c : Oracle), Computable q ∧ Computable c ∧
    ∀ x i, f x i = parity x (q i) ⊻ c i

theorem query {q : ℕ → ℕ} (hq : Computable q) :
    Affine fun x i => x (q i) :=
  ⟨fun i => [q i], fun _ => false, Computable.list_cons.comp hq (Computable.const []),
   Computable.const _, fun x i => by simp [parity]⟩

theorem constant {c : Oracle} (hc : Computable c) : Affine fun _ => c :=
  ⟨fun _ => [], c, Computable.const _, hc, fun x i => by simp [parity]⟩

theorem Affine.comp {f g} (hf : Affine f) (hg : Affine g) :
    Affine fun x => f (g x) := by
  obtain ⟨p,b,hp,hb,ef⟩ := hf
  obtain ⟨q,c,hq,hc,eg⟩ := hg
  refine ⟨fun i => ((p i).map q).flatten, fun i => parity c (p i) ⊻ b i,
    Primrec.list_flatten.to_comp.comp ((map_comp hq).comp hp),
    xor_comp ((parity_comp hc).comp hp) hb, ?_⟩
  intro x i
  have e : g x = fun j => parity x (q j) ⊻ c j := funext (eg x)
  dsimp only
  rw [ef, e, parity_xor, parity_flat, Bool.xor_assoc]

def Reduces (X Y : Oracle) : Prop := ∃ f, Affine f ∧ f Y = X

theorem Reduces.refl (X : Oracle) : Reduces X X := ⟨_, query Computable.id, rfl⟩

theorem Reduces.trans {X Y Z : Oracle} (h : Reduces X Y) (k : Reduces Y Z) :
    Reduces X Z := by
  obtain ⟨f,hf,rfl⟩ := h
  obtain ⟨g,hg,rfl⟩ := k
  exact ⟨_, hf.comp hg, rfl⟩

def equiv : Setoid Oracle where
  r X Y := Reduces X Y ∧ Reduces Y X
  iseqv := ⟨fun _ => ⟨.refl _,.refl _⟩, fun h => h.symm,
    fun h k => ⟨h.1.trans k.1,k.2.trans h.2⟩⟩

def Degree := Quotient equiv
def deg (x : Oracle) : Degree := Quotient.mk equiv x

instance : LE Degree where
  le := Quotient.lift₂ Reduces (by
    intro x y a b hx hy
    exact propext ⟨fun h => hx.2.trans (h.trans hy.1), fun h => hx.1.trans (h.trans hy.2)⟩)

theorem deg_le {x y : Oracle} : deg x ≤ deg y ↔ Reduces x y := Iff.rfl

instance : PartialOrder Degree where
  le_refl x := Quotient.inductionOn x Reduces.refl
  le_trans x y z := Quotient.inductionOn₃ x y z fun _ _ _ => Reduces.trans
  le_antisymm x y := Quotient.inductionOn₂ x y fun _ _ h k => Quotient.sound ⟨h,k⟩

end Lin
