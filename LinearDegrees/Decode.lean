module
public import LinearDegrees.Triangular

/-! Eliminate earlier input bits by symbolic list substitution. Only
queries to the original output oracle remain in the compiled rows. -/
@[expose] public section
namespace Lin.Triangle

abbrev Table := List (List ℕ)

def read (t : Table) (i : ℕ) := t[i]?.getD []

def compileRow (t : Table) (p : RowPair) : List ℕ :=
  p.1 ++ substRows (read t) p.2

theorem compile_comp : Computable₂ compileRow := by
  have h : Primrec (fun v : Table × RowPair => v.2.2.map (read v.1)) := by
    refine Primrec.list_map (Primrec.snd.comp Primrec.snd) ?_
    exact (Primrec.option_getD.comp (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (Primrec.const [])).to₂
  exact (Computable.list_append.comp (Computable.fst.comp Computable.snd)
    (Primrec.list_flatten.to_comp.comp h.to_comp)).to₂

variable {L : Oracle → Oracle} (d : Triangle L)

def table : ℕ → Table
  | 0 => List.replicate d.r []
  | n+1 => table n ++ [compileRow (table n) (d.rows n)]

theorem table_comp : Computable d.table := by
  let step := fun (_ : ℕ) (v : ℕ × Table) => v.2 ++ [compileRow v.2 (d.rows v.1)]
  have hs : Computable₂ step := (Computable.list_concat.comp
    (Computable.snd.comp Computable.snd) (compile_comp.comp (Computable.snd.comp Computable.snd)
      (d.eff.comp (Computable.fst.comp Computable.snd)))).to₂
  apply (Computable.nat_rec Computable.id (Computable.const (List.replicate d.r [])) hs).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [table]
    exact congrArg (fun t => step n (n,t)) ih

theorem table_length (n : ℕ) : (d.table n).length = n + d.r := by
  induction n with
  | zero => simp [table]
  | succ n ih => simp [table, ih]; omega

theorem table_spec (x : Oracle) (hx : Vanish d.r x) (n : ℕ) :
    ∀ i < n + d.r, parity (L x) (read (d.table n) i) = x i := by
  induction n with
  | zero =>
    intro i hi
    rw [Nat.zero_add] at hi
    simp [read,table,hi,parity,hx i hi]
  | succ n ih =>
    intro i hi
    rw [table]
    by_cases e : i < n+d.r
    · have lt : i < (d.table n).length := by rwa [table_length]
      simpa only [read,List.getElem?_append_left lt] using ih i e
    · have eq : i = n+d.r := by omega
      subst i
      have l := d.table_length n
      have r : read (d.table n ++ [compileRow (d.table n) (d.rows n)]) (n+d.r) =
          compileRow (d.table n) (d.rows n) := by
        simp [read,l]
      rw [r,d.eq n x]
      unfold compileRow substRows
      rw [parity_append,parity_flat,parity_eq (l := (d.rows n).2) (y := x)
        (fun j hj => ih j (d.short n j hj))]

theorem decode (x : Oracle) (hx : Vanish d.r x) : deg x ≤ deg (L x) := by
  let q := fun i => read (d.table (i+1)) i
  have hq : Computable q :=
    (Computable.list_getElem?.comp (d.table_comp.comp Computable.succ)
      Computable.id).option_getD (Computable.const [])
  have f : Affine (applyRows q) :=
    ⟨q,_,hq,Computable.const false,fun _ _ => by simp [applyRows]⟩
  exact deg_le.mpr ⟨_,f,funext fun i => d.table_spec x hx (i+1) i (by omega)⟩

end Lin.Triangle
