module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.seidel_fibre_cotangent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.fibre_translation
public noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open SemiCartesianMonoidalCategory AlgebraicGeometry.ComplexProjectiveSpace

namespace HodgeAtoms

attribute [local instance] pointVarietyAction
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "P₁" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "P" => puncturedPlane

variable {k : ℤ} {Y : SmoothProjectiveComplexVariety} [MulAction ℂˣ (ComplexPoint Y.over)]
open Scheme.Modules Stacks.AlgebraicGeometry.Scheme.Hom

/-- The value of a frame over a test point, using prescribed identifications
of the two underlying points. -/
def pointedFrameValue {A B C D : Scheme.{0}} {x : A ⟶ B} {y : A ⟶ C}
    {M : B.Modules} {N : C.Modules}
    (e : (pullback x).obj M ≅ (pullback y).obj N)
    (u : D ⟶ A) {b : D ⟶ B} {c : D ⟶ C} (hb : u ≫ x = b) (hc : u ≫ y = c) :
    (pullback b).obj M ≅ (pullback c).obj N :=
  ((pullbackComp u x ≪≫ pullbackCongr hb).app M).symm ≪≫ (pullback u).mapIso e ≪≫
    (pullbackComp u y ≪≫ pullbackCongr hc).app N

/-- Multiplying a nonzero vector by a scalar changes the cotangent frame by
the differential of the action of the corresponding power of that scalar. -/
theorem seidelCotangentTransition (E : SeidelVariety k Y) (E₀ : SeidelVariety k pointVariety)
    (f : E.variety.over ⟶ E₀.variety.over)
    (hf : ∀ v y, Point.map f (E.points (seidelMk k v y)) =
        E₀.points (seidelMk k v pointVarietyPoint))
    (p : ComplexPoint Y.over) (c : P₁ ⟶ E.variety.over)
    (hc : ∀ v : SeidelVector, Point.map c (vectorToComplexPoint (n := 1) v.val v.property) =
        E.points (seidelMk k v p)) :
    ∃ (π : P ⟶ P₁)
      (e : (pullback (π.left ≫ c.left)).obj (relativeDifferentials f.left) ≅
        (pullback ((P).hom ≫ p.left)).obj (relativeDifferentials Y.over.hom)),
      (∀ u : ComplexPoint P, u ≫ π = vectorToComplexPoint (n := 1)
        (puncturedPlaneVector u).val (puncturedPlaneVector u).property) ∧
      ∀ (u v : ComplexPoint P) (s : ℂˣ) (_ : puncturedPlaneVector v = s • puncturedPlaneVector u)
        (t : Y.over ⟶ Y.over) (_ : ∀ y : ComplexPoint Y.over, Point.map t y = (s ^ k : ℂˣ) • y)
        (ht : p.left ≫ t.left = p.left)
        (b : S ⟶ E.variety.scheme) (hu : u.left ≫ π.left ≫ c.left = b)
        (hv : v.left ≫ π.left ≫ c.left = b)
        (hp : u.left ≫ (P).hom ≫ p.left = p.left) (hp' : v.left ≫ (P).hom ≫ p.left = p.left),
        (pointedFrameValue e u.left hu hp).hom =
        (pointedFrameValue e v.left hv hp').hom ≫
          pointedRelativeDifferential p.left p.left t.left Y.over.hom Y.over.hom (𝟙 S)
            (t.w.trans (Category.comp_id _).symm) ht := by
  obtain ⟨π, e, hπ, he⟩ := seidelFibreCotangentComparison E E₀ f hf p c hc
  obtain ⟨m, hm, htrans⟩ := seidelFibreTranslation E
  refine ⟨π, e, hπ, ?_⟩
  have h (u : ComplexPoint P) (b : S ⟶ E.variety.scheme) (hu : u.left ≫ π.left ≫ c.left = b)
      (hp : u.left ≫ (P).hom ≫ p.left = p.left) :
      ∃ (i : S ⟶ E₀.variety.scheme) (hi : (m (puncturedPlaneVector u)).left ≫ f.left = Y.over.hom ≫ i)
        (hd : p.left ≫ (m (puncturedPlaneVector u)).left = b),
        (pointedFrameValue e u.left hu hp).hom =
          pointedRelativeDifferential p.left b _ _ _ i hi hd := by
    obtain ⟨i, hi, hd, _, eq⟩ := he u _ (hm _) b hu
    refine ⟨i, hi, hd, ?_⟩
    unfold pointedFrameValue
    rw [Iso.trans_hom, Iso.symm_hom, Iso.inv_comp_eq]
    exact eq
  intro u v s hs t ht hpt b hu hv hp hp'
  obtain ⟨i, hi, hd, eu⟩ := h u b hu hp
  obtain ⟨j, hj, hd', ev⟩ := h v b hv hp'
  rw [eu, ev]
  have heq : t ≫ m (puncturedPlaneVector v) = m (puncturedPlaneVector u) := by
    rw [hs]
    exact htrans _ s t ht
  exact (pointedRelativeDifferential_comp p.left p.left b t.left _ _ Y.over.hom Y.over.hom
    f.left (𝟙 S) j i (t.w.trans (Category.comp_id _).symm) hj hi hpt hd' hd
    (congrArg Over.Hom.left heq)).symm

end HodgeAtoms
