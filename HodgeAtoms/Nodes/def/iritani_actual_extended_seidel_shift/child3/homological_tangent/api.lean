module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.tangent_determinant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.homological_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_ring_domains.bounded_energy_support.ample_period_bounds.kronecker_bridge
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.homological_completion
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_class
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.product_tangent.pullback_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.chern_class_iso_invariant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.pairing_eq_singular_kronecker

public noncomputable section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open CategoryTheory.MonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective
open scoped AlgebraicGeometry

namespace HodgeAtoms

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "C₂" => ModuleCat.of ℂ ℂ

/-- The integral Novikov degree of an effective integral curve homology class on a smooth
projective complex variety is twice the complex Kronecker pairing of the first Chern class of
the tangent determinant with its complexification. -/
theorem homologicalNovikovDegree_eq_twice_tangentPairing (Y : SmoothProjectiveComplexVariety)
    (b : ↥(projectiveEffectiveCurveHomology Y.over)) :
    letI := ComplexPoint.secondCountableTopology Y.over
    letI : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) (Y.over.left ↘ Sℂ) :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
    let X := TopCat.of (ComplexPoint Y.over)
    let d := TopologicalSpace.dim Y.over.left
    let L := tangentDeterminant (R := ℂ) (X := Y.over.left) d
    (homologicalNovikovDegree Y b : ℂ) = 2 *
      (X.singularKronecker (R := C₂) (M := C₂) ℂ 2
        (complexIntegralClass X 2 (algebraicLineBundleFirstChernClass Y.over d L))).hom
        (integralToComplexHomology X 2 (IntegralKronecker.homologyComparison X 2 b.val)) := by
  classical
  let _ := ComplexPoint.secondCountableTopology Y.over
  let d := TopologicalSpace.dim Y.over.left
  have : SmoothOfRelativeDimension d (Y.over.left ↘ Sℂ) :=
    inferInstanceAs (SmoothOfRelativeDimension d Y.over.hom)
  have : Smooth (Y.over.left ↘ Sℂ) :=
    SmoothOfRelativeDimension.smooth d (Y.over.left ↘ Sℂ)
  let X := TopCat.of (ComplexPoint Y.over)
  let L := tangentDeterminant (R := ℂ) (X := Y.over.left) d
  let Ldual : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.over.left :=
    ⟨(ihom (canonicalSheaf Y.over d)).obj (SheafOfModules.unit Y.over.left.ringCatSheaf),
      (determinant_tangent_iso_dual_canonical Y.over d).2⟩
  have hObjEq : L.obj =
      (SheafOfModules.exteriorPower Y.over.left.sheaf d).obj
        ((ihom (letI : Y.over.left.Over (Spec (CommRingCat.of ℂ)) := ⟨Y.over.hom⟩;
          Y.over.left.relativeDifferentials ℂ)).obj
          (SheafOfModules.unit Y.over.left.ringCatSheaf)) := by
    obtain ⟨E, hEobj, hEeq⟩ := HodgeAtoms.exists_tangentDeterminant_eq ℂ Y.over.left d
    dsimp only [L]
    rw [hEeq]
    rw [TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant_obj_obj E]
    rw [hEobj]
    rw [TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual_obj]
    rw [TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials_obj]
    congr 1
  obtain ⟨eCan⟩ := (determinant_tangent_iso_dual_canonical Y.over d).1
  have eSheaf : L.obj ≅ Ldual.obj := eqToIso hObjEq ≪≫ eCan
  have eInv : L ≅ Ldual := ObjectProperty.isoMk _ eSheaf
  have ha : algebraicLineBundleFirstChernClass Y.over d L =
      algebraicLineBundleFirstChernClass Y.over d Ldual :=
    algebraicLineBundleFirstChernClass_eq_of_iso Y.over d eInv
  let z := IntegralKronecker.homologyComparison X 2 b.val
  let cDual := algebraicLineBundleFirstChernClass Y.over d Ldual
  let t : ℤ :=
    (X.singularKronecker ℤ 2 ((cochainModelComparison ℤ X 2).hom cDual)).hom z
  have hp : homologicalNovikovDegree Y b = t + t := by
    unfold homologicalNovikovDegree
    dsimp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply]
    unfold tangentFirstChernClass
    dsimp only
    rfl
  change (homologicalNovikovDegree Y b : ℂ) = 2 *
    (X.singularKronecker (R := C₂) (M := C₂) ℂ 2
      (complexIntegralClass X 2 (algebraicLineBundleFirstChernClass Y.over d L))).hom
      (integralToComplexHomology X 2 (IntegralKronecker.homologyComparison X 2 b.val))
  rw [hp, Int.cast_add]
  rw [ha]
  rw [← two_mul]
  rw [singularKronecker_complexIntegralClass_integralToComplexHomology X 2 cDual z]
  rfl

end HodgeAtoms
