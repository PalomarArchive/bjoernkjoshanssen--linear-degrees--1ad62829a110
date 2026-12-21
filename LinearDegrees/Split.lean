module
public import LinearDegrees.Readings
public import LinearDegrees.BorelGenericMeet

/-! Concrete counterpart of sums of cyclic submodules. -/
@[expose] public section
namespace Lin

def zero : Oracle := fun _ => false

theorem computable_le {x : Oracle} (hx : Computable x) (a : Degree) : deg x ≤ a := by
  obtain ⟨y,rfl⟩ := LinRep.deg_surjective a
  exact (constant hx).le y

instance : OrderBot Degree where
  bot := deg zero
  bot_le := computable_le (Computable.const false)

theorem is_comp {x : Oracle} : deg x ≤ ⊥ ↔ Computable x := by
  constructor
  · intro h
    obtain ⟨f,hf,rfl⟩ := deg_le.mp (show deg x ≤ deg zero from h)
    exact hf.apply_comp (Computable.const false)
  · exact fun h => computable_le h _

noncomputable instance : SemilatticeSup Degree where
  sup a b := deg (join (Classical.choose (LinRep.deg_surjective a))
    (Classical.choose (LinRep.deg_surjective b)))
  le_sup_left a _b := (Classical.choose_spec (LinRep.deg_surjective a)).ge.trans (left_le_join _ _)
  le_sup_right _a b := (Classical.choose_spec (LinRep.deg_surjective b)).ge.trans (right_le_join _ _)
  sup_le a b _ ha hb := join_le
    ((Classical.choose_spec (LinRep.deg_surjective a)).le.trans ha)
    ((Classical.choose_spec (LinRep.deg_surjective b)).le.trans hb)

theorem deg_join (x y : Oracle) : deg (join x y) = deg x ⊔ deg y :=
  le_antisymm (join_le le_sup_left le_sup_right) (sup_le (left_le_join _ _) (right_le_join _ _))

theorem plus_zero (x : Oracle) : plus x zero = x := by funext i; simp [plus,zero]

theorem plus_cancel (x y : Oracle) : plus x (plus x y) = y := by
  rw [plus_comm,plus_comm x y,cancel_plus]

theorem Affine.add {f} (hf : Affine f) (x y : Oracle) :
    f (plus x y) = plus (f x) (plus (f y) (f zero)) := by
  obtain ⟨q,c,_,_,e⟩ := hf
  have hz (l : List ℕ) : parity zero l = false := by
    induction l with
    | nil => rfl
    | cons i l ih => simp [zero,parity,ih]
  funext i
  simp only [plus,e,hz]
  rw [show parity (plus x y) (q i) = Bool.xor (parity x (q i)) (parity y (q i)) from parity_xor _ _ _]
  cases parity x (q i) <;> cases parity y (q i) <;> cases c i <;> rfl

theorem split {z : Oracle} {a b : Degree} (hz : deg z ≤ a ⊔ b) :
    ∃ x y, deg x ≤ a ∧ deg y ≤ b ∧ z = plus x y := by
  obtain ⟨u,rfl⟩ := LinRep.deg_surjective a
  obtain ⟨v,rfl⟩ := LinRep.deg_surjective b
  rw [← deg_join] at hz
  obtain ⟨f,hf,rfl⟩ := deg_le.mp hz
  have e : join u v = plus (join u zero) (join zero v) := by
    funext i; unfold plus join zero; cases i.bodd <;> simp
  have hz : ∀ a, deg zero ≤ a := fun _ => bot_le (α := Degree)
  refine ⟨_,_,(hf.le _).trans (join_le le_rfl (hz _)),
    deg_plus ((hf.le _).trans (join_le (hz _) le_rfl)) ((hf.le _).trans (hz _)), ?_⟩
  rw [e,hf.add]

theorem remove_disjoint {a b t : Degree} (h : Disjoint a t) (hb : b ≤ t) :
    LinRep.Meet (a ⊔ b) t b := by
  intro d
  refine ⟨fun e => ⟨e.trans le_sup_right,e.trans hb⟩,?_⟩
  obtain ⟨z,rfl⟩ := LinRep.deg_surjective d
  rintro ⟨e,k⟩
  obtain ⟨x,y,hx,hy,rfl⟩ := split e
  have hx' : deg x ≤ t := by simpa only [cancel_plus] using deg_plus k (hy.trans hb)
  exact deg_plus ((h hx hx').trans bot_le) hy

end Lin
