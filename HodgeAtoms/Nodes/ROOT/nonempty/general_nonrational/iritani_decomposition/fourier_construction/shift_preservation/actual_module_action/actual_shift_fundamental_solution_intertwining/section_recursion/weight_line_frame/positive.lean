module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.weight_line_frame.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.weight_line_frame.value
import StacksFrontier.AlgebraicGeometry.IdealOfClosedSubscheme.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Cohomology
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open SemiCartesianMonoidalCategory AlgebraicGeometry.ComplexProjectiveSpace

namespace HodgeAtoms

attribute [local instance] pointVarietyAction
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "P₁" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "P" => puncturedPlane
open Scheme.Modules TauCeti.AlgebraicGeometry

/-- The hyperplane frame scales by the multiplier of the nonzero vector. -/
theorem seidelPositiveLineFrame
    (π : P ⟶ P₁)
    (hπ : ∀ u : ComplexPoint P, u ≫ π = vectorToComplexPoint (n := 1)
      (puncturedPlaneVector u).val (puncturedPlaneVector u).property)
    (e₁ : projectiveLine ℂ ≅ (P₁).left)
    (he₁ : e₁.hom ≫ (P₁).hom = projectiveLine ℂ ↘ Spec (CommRingCat.of ℂ))
    :
    ∃ (L : InvertibleSheaf (P₁).left)
      (e : (pullback π.left).obj L.obj ≅
        (pullback (P).hom).obj (SheafOfModules.unit (Spec (CommRingCat.of ℂ)).ringCatSheaf)),
      ((InvertibleSheaf.pullback e₁.hom).obj L).eulerDegree ℂ = 1 ∧
      ∀ (u v : ComplexPoint P) (s : ℂˣ) (_ : puncturedPlaneVector v = s • puncturedPlaneVector u)
        (x : S ⟶ (P₁).left) (hu : u.left ≫ π.left = x) (hv : v.left ≫ π.left = x),
        (pointedFrameValue e v.left hv v.w).hom =
        (pointedFrameValue e u.left hu u.w).hom ≫ globalSectionsSmul _
          ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv s.val) := by
  obtain ⟨L, ⟨i⟩, hl⟩ := seidelHyperplaneDegree e₁ he₁
  obtain ⟨e, he⟩ := seidelPlaneCoordinateFrame π hπ
  let A := Stacks.ProjectiveSpaceModuli.universalTupleOver 1 S
  let a := (pullback π.left).mapIso i ≪≫ e
  let E := a ≪≫ (pullbackObjUnitIso (P).hom).symm
  refine ⟨L, E, hl, ?_⟩
  intro u v s h x hu hv
  obtain ⟨j, hj⟩ := Function.ne_iff.mp (puncturedPlaneVector u).property
  let t := i.inv.app ⊤ (A.coord j)
  let z := Stacks.AlgebraicGeometry.pullbackGlobalSections x L.obj t
  let ι := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
  have hh (w : ComplexPoint P) (hw : w.left ≫ π.left = x) :
      ((pointedFrameValue E w.left hw w.w).hom ≫ (pullbackObjUnitIso (𝟙 S)).hom).app ⊤ z =
        ι ((puncturedPlaneVector w).val j) := by
    have ht : ((pullback π.left).map i.hom).app ⊤
        (Stacks.AlgebraicGeometry.pullbackGlobalSections π.left L.obj t) =
        Stacks.AlgebraicGeometry.pullbackGlobalSections π.left A.bundle (A.coord j) := by
      have H := ConcreteCategory.congr_hom
        (Stacks.AlgebraicGeometry.IdealOfClosedSubscheme.pullbackGlobalSections_naturality_app
          π.left i.hom) t
      refine H.trans ?_
      have hi : i.hom.app ⊤ t = A.coord j := by
        change (i.inv ≫ i.hom).app ⊤ _ = _
        rw [i.inv_hom_id]
        rfl
      change Stacks.AlgebraicGeometry.pullbackGlobalSections π.left A.bundle (i.hom.app ⊤ t) = _
      rw [hi]
    refine (pointedFrameValue_section a w.left hw w.w t).trans ?_
    change w.left.appTop (e.hom.app ⊤ (((pullback π.left).map i.hom).app ⊤ _)) = _
    rw [ht]
    exact (Iso.hom_inv_id_apply (Scheme.ΓSpecIso (CommRingCat.of ℂ)) _).symm.trans
      (congrArg ι (he w j))
  refine pointedFrameValue_scale _ _ (pullbackObjUnitIso (𝟙 S)) z
    (ι ((puncturedPlaneVector u).val j)) _ ((isUnit_iff_ne_zero.mpr hj).map ι.hom) (hh u hu) ?_
  rw [hh v hv, h]
  exact map_mul ι.hom s.val ((puncturedPlaneVector u).val j)

end HodgeAtoms
