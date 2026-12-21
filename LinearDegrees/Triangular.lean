module
public import LinearDegrees.Rows

/-! Iterate a single row backwards through the recurrence. The first
list queries L(x) and the second uses only earlier bits of x. -/
@[expose] public section
namespace Lin

def substRows (q : ℕ → List ℕ) (l : List ℕ) := (l.map q).flatten

theorem subst_comp {q : ℕ → List ℕ} (hq : Computable q) : Computable (substRows q) :=
  Primrec.list_flatten.to_comp.comp (map_comp hq)

theorem parity_succ (x : Oracle) (l : List ℕ) :
    parity x (l.map Nat.succ) = parity (tail x) l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [parity,ih,tail]

abbrev RowPair := List ℕ × List ℕ

def advance (q c : ℕ → List ℕ) (v : RowPair) : RowPair :=
  (substRows q v.1, substRows c v.1 ++ v.2.map Nat.succ)

theorem advance_comp {q c} (hq : Computable q) (hc : Computable c) :
    Computable (advance q c) :=
  ((subst_comp hq).comp Computable.fst).pair (Computable.list_append.comp
    ((subst_comp hc).comp Computable.fst) ((map_comp Computable.succ).comp Computable.snd))

theorem iter_comp {α : Type} [Primcodable α] {f : α → α} (hf : Computable f) (a : α) :
    Computable (fun n : ℕ => f^[n] a) := by
  apply (Computable.nat_rec Computable.id (Computable.const a)
    (hf.comp (Computable.snd.comp Computable.snd)).to₂).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact congrArg f ih

structure Triangle (L : Oracle → Oracle) where
  r : ℕ
  rows : ℕ → RowPair
  eff : Computable rows
  short : ∀ n, Short (rows n).2 (n+r)
  eq : ∀ n x, x (n+r) = Bool.xor (parity (L x) (rows n).1) (parity x (rows n).2)

theorem Lift.triangle {π} (d : Lift π) : Nonempty (Triangle d.L) := by
  obtain ⟨q,c,m,hq,hc,hshort,rec⟩ := d.recurrence
  obtain ⟨j,r,l,mr,hl,hp⟩ := d.pivot m
  let v : ℕ → RowPair := fun n => (advance q c)^[n] ([j],l)
  have step (n) : v (n+1) = advance q c (v n) := Function.iterate_succ_apply' _ _ _
  refine ⟨⟨r,v,iter_comp (advance_comp hq hc) _,?_,?_⟩⟩
  · intro n
    induction n with
    | zero => rw [Nat.zero_add]; exact hl
    | succ n ih =>
      rw [step]
      intro i hi
      simp only [advance,substRows,List.mem_append,List.mem_flatten,List.mem_map] at hi
      rcases hi with ⟨_,⟨k,_,rfl⟩,hk⟩ | ⟨k,hk,rfl⟩
      · have := hshort k i hk; omega
      · have := ih k hk; omega
  · intro n
    induction n with
    | zero =>
      intro x
      rw [Nat.zero_add]
      change x r = Bool.xor (parity (d.L x) [j]) (parity x l)
      simp [parity,hp]
    | succ n ih =>
      intro x
      rw [step,show n+1+r = n+r+1 by omega]
      change tail x (n+r) = _
      rw [ih (tail x),rec]
      have add (a b : Oracle) (s : List ℕ) :
          parity (plus a b) s = Bool.xor (parity a s) (parity b s) := parity_xor _ _ _
      rw [add]
      simp only [advance,substRows,parity_append,parity_flat,parity_succ]
      rw [Bool.xor_assoc]
      rfl

end Lin
