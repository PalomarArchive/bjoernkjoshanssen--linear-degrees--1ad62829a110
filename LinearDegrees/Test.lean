module
public import LinearDegrees.Frame

/-! A test that can be pulled back by an arbitrary order automorphism.
The order parameters are allowed to move, the bits of the reading stay fixed. -/
@[expose] public section
namespace Lin
open LinRep (Meet)

structure Params where
  A : Degree
  B : Degree
  J : Degree
  E : Degree
  T : Degree
  C : ℕ → Degree
  K : Bool → Degree

noncomputable def params (a b : Oracle) : Params where
  A := deg a
  B := deg b
  J := deg marker
  E := edge b observe a
  T := edge b predict a
  C n := edge b (fun x => column x n) a
  K i := deg (plus b (tag i))

/-- Only the order conditions needed for extraction are imposed. -/
def Test (p : Params) (U : Degree) (z : Oracle) : Prop :=
  ∃ s F G w : Degree, U ≤ s ∧ p.J ≤ s ∧ p.A ≤ F ⊔ U ∧ p.A ≤ G ⊔ s ∧
    Disjoint w s ∧ Meet (p.E ⊔ G) (p.B ⊔ s) w ∧ Meet (p.T ⊔ F) (p.B ⊔ s) w ∧
    ∀ n, Disjoint (p.K (z n)) s ∧ Meet (p.C n ⊔ G) (p.B ⊔ s) (p.K (z n))

theorem column_affine (n : ℕ) : Affine fun x => column x n :=
  query (Primrec₂.natPair.comp (Primrec.const n) Primrec.id).to_comp

theorem tag_le (i : Bool) : deg (tag i) ≤ deg marker := by
  cases i
  · exact computable_le (Computable.const false) _
  · exact le_rfl

theorem test_reading {a b z : Oracle} {U : Degree} (h : Test (params a b) U z) :
    Reading U z := by
  obtain ⟨s,F,G,w,hu,hj,hF,hG,hd,hE,hT,hn⟩ := h
  obtain ⟨x,hx,ef⟩ := choose_graph (a := a) hF
  obtain ⟨g,hg,eg⟩ := choose_graph (a := a) hG
  have hxs := hx.trans hu
  refine ⟨x,g,hx,compare_edges (b := b) hd ((observe_affine.le _).trans hg)
    ((predict_affine.le _).trans hxs)
    (edge_below observe_affine hg eg hE) (edge_below predict_affine hxs ef hT),?_⟩
  intro n
  exact compare_edges (b := b) (hn n).1 (((column_affine n).le g).trans hg)
    ((tag_le _).trans hj) (edge_below (column_affine n) hg eg (hn n).2) le_rfl

theorem test_countable (a b : Oracle) (U : Degree) :
    Countable {z // Test (params a b) U z} := by
  let _ := reading_countable U
  exact (show Function.Injective (fun z : {z // Test (params a b) U z} =>
    (⟨z.val,test_reading z.property⟩ : {z // Reading U z})) from
      fun _ _ h => Subtype.ext (congrArg (fun z : {z // Reading U z} => z.val) h)).countable

theorem test_of_array {a b x g : Oracle} {s : Degree} (ha : Free a) (hb : Free b)
    (da : Disjoint (deg a) (deg b ⊔ s)) (db : Disjoint (deg b) s)
    (hx : deg x ≤ s) (hj : deg marker ≤ s) (hg : deg g ≤ s)
    (obs : observe g = predict x) (hr : Reads g x) : Test (params a b) (deg x) x := by
  refine ⟨s,deg (plus a x),deg (plus a g),edge b predict x,hx,hj,
    recover a x,(recover a g).trans (sup_le_sup_left hg _),?_,?_,?_,?_⟩
  · exact graph_disjoint hb db ((predict_affine.le x).trans hx)
  · have h := edge_meet observe_affine ha da hg
    unfold edge at h
    rw [obs] at h
    exact h
  · exact edge_meet predict_affine ha da hx
  · intro n
    refine ⟨graph_disjoint hb db ((tag_le _).trans hj),?_⟩
    have he : deg (plus b (column g n)) = deg (plus b (tag (x n))) := by
      have eq : plus (plus b (column g n)) (plus (column g n) (tag (x n))) =
          plus b (tag (x n)) := by
        funext i; simp only [plus]
        cases b i <;> cases column g n i <;> cases tag (x n) i <;> rfl
      have c := computable_le (hr n)
      apply le_antisymm
      · have t := deg_plus (x := plus b (tag (x n))) le_rfl (c _)
        rwa [← eq,cancel_plus,eq] at t
      · have t := deg_plus (x := plus b (column g n)) le_rfl (c _)
        rwa [eq] at t
    change Meet _ _ (deg (plus b (tag (x n))))
    rw [← he]
    exact edge_meet (column_affine n) ha da hg

noncomputable def Params.map (π : Degree ≃o Degree) (p : Params) : Params :=
  ⟨π p.A,π p.B,π p.J,π p.E,π p.T,fun n => π (p.C n),fun i => π (p.K i)⟩

theorem disj_map (π : Degree ≃o Degree) {a b : Degree} (h : Disjoint a b) :
    Disjoint (π a) (π b) := by
  intro c hc hd
  obtain ⟨x,rfl⟩ := π.surjective c
  simpa using π.monotone (h (π.le_iff_le.mp hc) (π.le_iff_le.mp hd))

theorem Test.map {p U z} (h : Test p U z) (π : Degree ≃o Degree) :
    Test (p.map π) (π U) z := by
  obtain ⟨s,F,G,w,u,j,f,g,d,e,t,k⟩ := h
  refine ⟨π s,π F,π G,π w,π.monotone u,π.monotone j,?_,?_,?_,?_,?_,?_⟩
  · simpa [Params.map] using π.monotone f
  · simpa [Params.map] using π.monotone g
  · exact disj_map π d
  · simpa [Params.map] using e.map π
  · simpa [Params.map] using t.map π
  · intro n
    exact ⟨disj_map π (k n).1,by simpa [Params.map] using (k n).2.map π⟩

theorem transport (p : Params) (π : Degree ≃o Degree) (U : Degree) (z : Oracle) :
    Test (p.map π.symm) U z ↔ Test p (π U) z := by
  constructor
  · intro h
    have e : (p.map π.symm).map π = p := by cases p; simp [Params.map]
    exact e ▸ h.map π
  · intro h
    simpa using h.map π.symm

end Lin
