module
public import LinearDegrees.Generic
@[expose] public section
namespace Lin

theorem parity_perm {l k : List ℕ} (h : l.Perm k) (x : Oracle) :
    parity x l = parity x k := by
  induction h with
  | nil => rfl
  | cons i _ ih => simp [parity,ih]
  | swap i j l => simp only [parity]; cases x i <;> cases x j <;> simp
  | trans _ _ e f => exact e.trans f

theorem parity_eq {l : List ℕ} {x y : Oracle} (h : ∀ i ∈ l, x i = y i) :
    parity x l = parity y l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [parity, parity, h i (by simp), ih (fun j hj => h j (by simp [hj]))]

theorem sensitive {l : List ℕ} {x y : Oracle} {j : ℕ} (hl : l.Nodup) (hj : j ∈ l)
    (h : ∀ i, i ≠ j → x i = y i) (hne : x j ≠ y j) : parity x l ≠ parity y l := by
  have e : parity x (l.erase j) = parity y (l.erase j) :=
    parity_eq fun i hi => h i (fun e => hl.not_mem_erase (e ▸ hi))
  rw [parity_perm (List.perm_cons_erase hj) x, parity_perm (List.perm_cons_erase hj) y,
      parity,parity,e]
  simpa

def toggle (i : ℕ) (l : List ℕ) : List ℕ :=
  if i ∈ l then l.filter (fun j => decide (j ≠ i)) else i :: l

theorem mem_prim : PrimrecRel (fun (l : List ℕ) (j : ℕ) => j ∈ l) :=
  Primrec.eq.exists_mem_list.of_eq (by simp)

theorem toggle_prim : Primrec₂ toggle := by
  apply Primrec.ite (mem_prim.comp Primrec.snd Primrec.fst)
  · exact (show PrimrecRel (fun j i : ℕ => j ≠ i) from Primrec.eq.not).listFilter.comp
      Primrec.snd Primrec.fst
  · exact Primrec.list_cons

def normalize (l : List ℕ) := l.foldr toggle []

theorem normalize_prim : Primrec normalize :=
  Primrec.list_foldr Primrec.id (Primrec.const []) (toggle_prim.comp
    (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

theorem normal (l : List ℕ) : (normalize l).Nodup ∧ ∀ x, parity x (normalize l) = parity x l := by
  induction l with
  | nil => exact ⟨by simp [normalize], fun _ => rfl⟩
  | cons i l ih =>
    change (toggle i (normalize l)).Nodup ∧ _
    change _ ∧ ∀ x, parity x (toggle i (normalize l)) = _
    unfold toggle
    split
    · rename_i h
      have he : (normalize l).filter (fun j => decide (j ≠ i)) = (normalize l).erase i := by
        rw [ih.1.erase_eq_filter]; congr 1
      rw [he]
      refine ⟨ih.1.erase _,fun x => ?_⟩
      rw [parity,← ih.2 x, parity_perm (List.perm_cons_erase h) x,parity]
      simp
    · exact ⟨List.nodup_cons.mpr ⟨by assumption,ih.1⟩,fun x => by simp [parity,ih.2]⟩

theorem Affine.normal_form {f} (hf : Affine f) :
    ∃ (q : ℕ → List ℕ) (c : Oracle), Computable q ∧ Computable c ∧
      (∀ i, (q i).Nodup) ∧ ∀ x i, f x i = Bool.xor (parity x (q i)) (c i) := by
  obtain ⟨q,c,hq,hc,e⟩ := hf
  exact ⟨_,c,normalize_prim.to_comp.comp hq,hc,fun i => (normal _).1,
    fun x i => (e x i).trans (by simp [(normal _).2])⟩

end Lin
