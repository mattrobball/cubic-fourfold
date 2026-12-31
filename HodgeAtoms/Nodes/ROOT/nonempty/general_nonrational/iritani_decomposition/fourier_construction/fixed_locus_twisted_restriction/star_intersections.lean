module
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- Pairwise intersections in an ordered star lie at markings. On arbitrary
test schemes the intersection of an arm and the centre is the common section. -/
theorem bigJFixed_star_intersections {S Q : Scheme.{0}} {n : ℕ} {m : Fin (n+1) → ℕ}
    (X : ∀ i, PointedPrestableFamily S (m i))
    (s : Fin n ↪ Fin (m 0)) (t : ∀ w : Fin n, Fin (m w.succ))
    (j : ∀ i, (X i).total ⟶ Q) [∀ i, IsClosedImmersion (j i)]
    (hi : ∀ w, (X 0).marking (s w) ≫ j 0 = (X w.succ).marking (t w) ≫ j w.succ)
    (gl : ∀ (Z : Scheme.{0}) (f : ∀ i, (X i).total ⟶ Z),
      (∀ w, (X 0).marking (s w) ≫ f 0 = (X w.succ).marking (t w) ≫ f w.succ) →
        ∃! F : Q ⟶ Z, ∀ i, j i ≫ F = f i) :
    (∀ i h, h ≠ i → ∃ p, (j i) ⁻¹' Set.range (j h) ⊆ Set.range ((X i).marking p)) ∧
    ∀ (w : Fin n) (V : Scheme.{0}) (a : V ⟶ (X 0).total) (b : V ⟶ (X w.succ).total),
      a ≫ j 0 = b ≫ j w.succ →
        a = b ≫ (X w.succ).toBase ≫ (X 0).marking (s w) ∧
        b = b ≫ (X w.succ).toBase ≫ (X w.succ).marking (t w) := by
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
  constructor
  · intro i h ne
    cases i using Fin.cases with
    | zero =>
      cases h using Fin.cases with
      | zero => exact (ne rfl).elim
      | succ w => exact ⟨s w,fun _ hx => core w hx⟩
    | succ w =>
      refine ⟨t w,?_⟩
      cases h using Fin.cases with
      | zero =>
        rintro x ⟨y,hy⟩
        obtain ⟨z,rfl⟩ := core w (x := y) ⟨x,hy.symm⟩
        refine ⟨z,(j w.succ).isClosedEmbedding.injective ?_⟩
        rw [← Scheme.Hom.comp_apply,← hi]
        exact hy
      | succ v =>
        intro x hx
        exact (Set.disjoint_left.mp ((X 0).pairwise_disjoint_range
          (show s w ≠ s v from fun e => ne (congrArg Fin.succ (s.injective e.symm))))
          (arm w ⟨x,rfl⟩) (arm v hx)).elim
  · intro w V a b e
    have z := congrArg (fun g => g ≫ r) e
    rw [Category.assoc,h0,Category.comp_id,Category.assoc,hw] at z
    refine ⟨z,(cancel_mono (j w.succ)).mp ?_⟩
    rw [← e,z]
    simp only [Category.assoc,hi]
end HodgeAtoms
