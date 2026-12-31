module
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_intersections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.punctured_fibre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.clutch_cover
public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- The fibrewise topological data of a glued family with a distinguished
free output marking. Each arm intersects the centre once in each fibre. -/
theorem bigJFixed_star_fibre_ranges {S Q : Scheme.{0}} {n : ℕ} {m : Fin (n+1) → ℕ}
    (X : ∀ i, PointedPrestableFamily S (m i))
    (s : Fin n ↪ Fin (m 0)) (t : ∀ w : Fin n, Fin (m w.succ))
    (j : ∀ i, (X i).total ⟶ Q) [∀ i, IsClosedImmersion (j i)]
    (π : Q ⟶ S) (over : ∀ i, j i ≫ π = (X i).toBase)
    (out : Fin (m 0)) (free : out ∉ Set.range s)
    (hi : ∀ w, (X 0).marking (s w) ≫ j 0 = (X w.succ).marking (t w) ≫ j w.succ)
    (gl : ∀ (Z : Scheme.{0}) (f : ∀ i, (X i).total ⟶ Z),
      (∀ w, (X 0).marking (s w) ≫ f 0 = (X w.succ).marking (t w) ≫ f w.succ) →
        ∃! F : Q ⟶ Z, ∀ i, j i ≫ F = f i) :
    let A := Set.range (j 0)
    let B := fun w : Fin n => Set.range (j w.succ)
    let x := (X 0).marking out ≫ j 0
    (∀ i h, i ≠ h → Disjoint (B i) (B h)) ∧
    A ∪ (⋃ i, B i) = Set.univ ∧
    (∀ u : S, x u ∈ A ∧ ∀ i, x u ∉ B i) ∧
    (∀ w, B w ∩ A = Set.range ((X 0).marking (s w) ≫ j 0)) ∧
    (∀ w u, ((B w ∩ A) ∩ π ⁻¹' {u}).Subsingleton) ∧
    (∀ w u, ((B w ∩ A) ∩ π ⁻¹' {u}).Nonempty) ∧
    (∀ w u, IsPreconnected ((A ∩ π ⁻¹' {u}) \ B w)) ∧
    (∀ w u, IsPreconnected (B w ∩ π ⁻¹' {u})) := by
  intro A B x
  let f : ∀ i, (X i).total ⟶ (X 0).total :=
    Fin.cons (α := fun i => (X i).total ⟶ (X 0).total) (𝟙 _)
      (fun w => (X w.succ).toBase ≫ (X 0).marking (s w))
  obtain ⟨r,hr,_⟩ := gl _ f (by
    intro w
    change _ ≫ 𝟙 _ = _ ≫ (X w.succ).toBase ≫ _
    rw [Category.comp_id,← Category.assoc,(X w.succ).marking_comp_toBase,Category.id_comp])
  have h0 : j 0 ≫ r = 𝟙 _ := hr 0
  have hw (w : Fin n) : j w.succ ≫ r = (X w.succ).toBase ≫ (X 0).marking (s w) := hr _
  have arm (w : Fin n) {x} (h : x ∈ Set.range (j w.succ)) :
      r x ∈ Set.range ((X 0).marking (s w)) := by
    obtain ⟨y,rfl⟩ := h
    rw [← Scheme.Hom.comp_apply,hw]
    exact ⟨_,rfl⟩
  have core (w : Fin n) {x} (h : j 0 x ∈ Set.range (j w.succ)) :
      x ∈ Set.range ((X 0).marking (s w)) := by
    have a := arm w h
    rw [← Scheme.Hom.comp_apply,h0] at a
    exact a
  have inter (w : Fin n) : B w ∩ A = Set.range ((X 0).marking (s w) ≫ j 0) := by
    ext y
    constructor
    · rintro ⟨h,⟨z,rfl⟩⟩
      obtain ⟨u,rfl⟩ := core w h
      exact ⟨u,rfl⟩
    · rintro ⟨u,rfl⟩
      exact ⟨⟨_,congrArg (fun f : S ⟶ Q => f u) (hi w).symm⟩,⟨_,rfl⟩⟩
  have single (w : Fin n) (u : S) :
      (B w ∩ A) ∩ π ⁻¹' {u} = {((X 0).marking (s w) ≫ j 0) u} := by
    rw [inter]
    have over' : ((X 0).marking (s w) ≫ j 0) ≫ π = 𝟙 _ := by
      rw [Category.assoc,over,PointedPrestableFamily.marking_comp_toBase]
    ext y
    constructor
    · rintro ⟨⟨v,rfl⟩,hv⟩
      have hv' : v = u := (congrArg (fun f : S ⟶ S => f v) over'.symm).trans hv
      subst v
      rfl
    · rintro rfl
      exact ⟨⟨_,rfl⟩,congrArg (fun f : S ⟶ S => f u) over'⟩
  refine ⟨?_,?_,?_,inter,?_,?_,?_,?_⟩
  · intro i h ne
    exact Set.disjoint_left.mpr fun y a b => Set.disjoint_left.mp
      ((X 0).pairwise_disjoint_range (fun e => ne (s.injective e))) (arm i a) (arm h b)
  · refine Set.eq_univ_of_forall fun y => ?_
    obtain ⟨i,hy⟩ := bigJFixed_clutch_cover (fun i => (X i).total) j (fun _ => 0) Fin.succ
      (fun w => (X 0).marking (s w)) (fun w => (X w.succ).marking (t w)) hi gl y
    cases i using Fin.cases with
    | zero => exact .inl hy
    | succ w => exact .inr (Set.mem_iUnion.mpr ⟨w,hy⟩)
  · intro u
    exact ⟨⟨_,rfl⟩,fun i h => Set.disjoint_left.mp
      ((X 0).pairwise_disjoint_range (show out ≠ s i from fun e => free ⟨i,e.symm⟩))
      ⟨u,rfl⟩ (core i h)⟩
  · intro w u
    rw [single]
    exact Set.subsingleton_singleton
  · intro w u
    rw [single]
    exact Set.singleton_nonempty _
  · intro w u
    refine (bigJFixed_punctured_fibre (X 0) (s w) π (j 0) (over 0) (B w) ?_ u).2
    refine Set.Subset.antisymm (fun _ h => core w h) ?_
    rintro y ⟨z,rfl⟩
    exact ⟨_,congrArg (fun f : S ⟶ Q => f z) (hi w).symm⟩
  · intro w u
    refine (bigJFixed_punctured_fibre (X w.succ) (t w) π (j w.succ) (over _) A ?_ u).1
    ext y
    constructor
    · intro h
      obtain ⟨z,hz⟩ := (Set.ext_iff.mp (inter w) _).mp ⟨⟨y,rfl⟩,h⟩
      rw [hi] at hz
      exact ⟨z,(j w.succ).isClosedEmbedding.injective hz⟩
    · rintro ⟨z,rfl⟩
      exact ⟨_,congrArg (fun f : S ⟶ Q => f z) (hi w)⟩
end HodgeAtoms
