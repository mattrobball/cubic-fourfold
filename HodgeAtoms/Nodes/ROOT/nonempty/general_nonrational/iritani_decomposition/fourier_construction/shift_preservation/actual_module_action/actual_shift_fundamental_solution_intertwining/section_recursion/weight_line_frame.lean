module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.seidel_cotangent_transition
public import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Cohomology
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.weight_line_frame.positive
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.weight_line_frame.transport
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.LineBundle.Dual
public noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open SemiCartesianMonoidalCategory AlgebraicGeometry.ComplexProjectiveSpace

namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

attribute [local instance] pointVarietyAction
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "P₁" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "P" => puncturedPlane
open Scheme.Modules TauCeti.AlgebraicGeometry

/-- A line of degree d has a frame on nonzero vectors scaling with exponent d. -/
theorem seidelWeightLineFrame
    (π : P ⟶ P₁)
    (hπ : ∀ u : ComplexPoint P, u ≫ π = vectorToComplexPoint (n := 1)
      (puncturedPlaneVector u).val (puncturedPlaneVector u).property)
    (e₁ : projectiveLine ℂ ≅ (P₁).left)
    (he₁ : e₁.hom ≫ (P₁).hom = projectiveLine ℂ ↘ Spec (CommRingCat.of ℂ))
    (d : ℤ) (hd : d = -1 ∨ d = 0 ∨ d = 1) :
    ∃ (L : InvertibleSheaf (P₁).left)
      (e : (pullback π.left).obj L.obj ≅
        (pullback (P).hom).obj (SheafOfModules.unit (Spec (CommRingCat.of ℂ)).ringCatSheaf)),
      ((InvertibleSheaf.pullback e₁.hom).obj L).eulerDegree ℂ = d ∧
      ∀ (u v : ComplexPoint P) (s : ℂˣ) (_ : puncturedPlaneVector v = s • puncturedPlaneVector u)
        (x : S ⟶ (P₁).left) (hu : u.left ≫ π.left = x) (hv : v.left ≫ π.left = x),
        (pointedFrameValue e v.left hv v.w).hom =
        (pointedFrameValue e u.left hu u.w).hom ≫ globalSectionsSmul _
          ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv (s.val ^ d)) := by
  obtain ⟨L, e, hl, he⟩ := seidelPositiveLineFrame π hπ e₁ he₁
  rcases hd with rfl | rfl | rfl
  · obtain ⟨E, hE⟩ := seidelDualFrame (D := S) L e
    refine ⟨L.dual, E, ?_, ?_⟩
    · rw [← LineBundleClass.eulerDegree_mk, ← LineBundleClass.pullback_mk,
        ← LineBundleClass.inv_mk, LineBundleClass.pullback_inv, projectiveLine.eulerDegree_inv,
        LineBundleClass.pullback_mk, LineBundleClass.eulerDegree_mk, hl]
    · intro u v s h x hu hv
      refine hE u.left v.left x (𝟙 S) hu hv u.w v.w _ _ ?_ (he u v s h x hu hv)
      rw [← map_mul, zpow_neg_one, inv_mul_cancel₀ s.ne_zero, map_one]
  · let i := InvertibleSheaf.trivialObjIsoUnit (P₁).left
    let E := pullbackObjUnitIso π.left ≪≫ (pullbackObjUnitIso (P).hom).symm
    refine ⟨InvertibleSheaf.trivial _, (pullback π.left).mapIso i ≪≫ E ≪≫
      (pullback (P).hom).mapIso (Iso.refl _), ?_, ?_⟩
    · rw [← LineBundleClass.eulerDegree_mk, ← LineBundleClass.pullback_mk,
        LineBundleClass.mk_trivial, LineBundleClass.pullback_one, LineBundleClass.eulerDegree_one]
    · intro u v s h x hu hv
      unfold E
      rw [pointedFrameValue_transport, pointedFrameValue_transport, pointedFrameValue_unit,
        pointedFrameValue_unit, zpow_zero, map_one, globalSectionsSmul_one, Category.comp_id]
  · refine ⟨L, e, hl, ?_⟩
    intro u v s h x hu hv
    rw [zpow_one]
    exact he u v s h x hu hv

end HodgeAtoms
