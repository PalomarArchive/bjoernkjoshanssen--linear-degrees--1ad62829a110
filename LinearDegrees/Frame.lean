module
public import LinearDegrees.Split

/-! Working with generators directly avoids forming a quotient ring of
matrices. A free generator detects operators with computable range. -/
@[expose] public section
namespace Lin
open LinRep (Meet)

def Free (a : Oracle) : Prop :=
  ∀ f, Affine f → Computable (f a) → ∀ x, Computable (f x)

theorem graph_disjoint {a x : Oracle} {s : Degree} (ha : Free a)
    (hs : Disjoint (deg a) s) (hx : deg x ≤ s) :
    Disjoint (deg (plus a x)) s := by
  intro d hd hds
  obtain ⟨z,rfl⟩ := LinRep.deg_surjective d
  obtain ⟨f,hf,rfl⟩ := deg_le.mp hd
  have hz : deg (f zero) ≤ s := (hf.le _).trans (show ⊥ ≤ s from bot_le)
  have u := deg_plus ((hf.le x).trans hx) hz
  rw [hf.add] at hds ⊢
  have v := deg_plus hds u
  rw [cancel_plus] at v
  have w := ha f hf (is_comp.mp (hs (hf.le a) v))
  exact deg_plus (is_comp.mpr (w _)) (deg_plus (is_comp.mpr (w _)) (is_comp.mpr (w _)))

theorem recover (a x : Oracle) : deg a ≤ deg (plus a x) ⊔ deg x := by
  simpa only [cancel_plus] using (deg_plus (x := plus a x) (y := x) le_sup_left le_sup_right :
    deg (plus (plus a x) x) ≤ deg (plus a x) ⊔ deg x)

theorem choose_graph {a : Oracle} {F U : Degree} (h : deg a ≤ F ⊔ U) :
    ∃ x, deg x ≤ U ∧ deg (plus a x) ≤ F := by
  obtain ⟨u,x,hu,hx,rfl⟩ := split h
  exact ⟨x,hx,by rwa [cancel_plus]⟩

def edge (b : Oracle) (f : Oracle → Oracle) (a : Oracle) := deg (plus b (f a))

theorem edge_le {a b x : Oracle} {f} (hf : Affine f) :
    edge b f x ≤ edge b f a ⊔ deg (plus a x) := by
  have h := deg_plus (x := plus b (f a)) (a := edge b f a ⊔ deg (plus a x))
    (y := plus (f (plus a x)) (f zero)) le_sup_left
    (deg_plus ((hf.le _).trans le_sup_right)
      ((hf.le zero).trans (show ⊥ ≤ _ from bot_le)))
  have e : plus (plus b (f a)) (plus (f (plus a x)) (f zero)) = plus b (f x) := by
    rw [hf.add]
    funext i; simp only [plus]
    cases b i <;> cases f a i <;> cases f x i <;> cases f zero i <;> rfl
  rwa [e] at h

theorem edge_meet {a b x : Oracle} {s : Degree} {f} (hf : Affine f)
    (ha : Free a) (hs : Disjoint (deg a) (deg b ⊔ s)) (hx : deg x ≤ s) :
    Meet (edge b f a ⊔ deg (plus a x)) (deg b ⊔ s) (edge b f x) := by
  have eq : edge b f a ⊔ deg (plus a x) = deg (plus a x) ⊔ edge b f x := by
    have e := edge_le (a := x) (b := b) (x := a) hf
    rw [plus_comm x a, sup_comm] at e
    exact le_antisymm (sup_le e le_sup_left)
      (sup_le le_sup_right (edge_le hf))
  rw [eq]
  exact remove_disjoint (graph_disjoint ha hs (hx.trans le_sup_right))
    (deg_plus le_sup_left ((hf.le x).trans (hx.trans le_sup_right)))

theorem edge_below {a b x : Oracle} {s F w : Degree} {f} (hf : Affine f)
    (hx : deg x ≤ s) (he : deg (plus a x) ≤ F)
    (h : Meet (edge b f a ⊔ F) (deg b ⊔ s) w) : edge b f x ≤ w :=
  (h _).mpr ⟨(edge_le hf).trans (sup_le_sup_left he _),
    deg_plus le_sup_left ((hf.le x).trans (hx.trans le_sup_right))⟩

theorem compare_edges {b x y : Oracle} {s w : Degree} (hd : Disjoint w s)
    (hx : deg x ≤ s) (hy : deg y ≤ s) (h : deg (plus b x) ≤ w)
    (k : deg (plus b y) ≤ w) : Computable (plus x y) := by
  have e : plus (plus b x) (plus b y) = plus x y := by
    funext i; simp only [plus]; cases b i <;> cases x i <;> cases y i <;> rfl
  have l := deg_plus h k
  rw [e] at l
  exact is_comp.mp (hd l (deg_plus hx hy))

end Lin
