module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.transpose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.shift
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_upper_truncation

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe w

namespace HodgeAtoms.Stack

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}

/-- Degree-one detection by pullback followed by ordinary module evaluation. -/
public theorem ringedTopos_degreeOne_evaluation_injective (φ : RingedToposMorphism R S)
    [(moduleDirectImage φ).Additive]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [(ringedToposTotalLeftPullback R S φ).CommShift ℤ]
    (L : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))) [L.IsLE 0]
    (M : SheafOfModules.{w} (ringCatSheaf R)) (N : SheafOfModules.{w} (ringCatSheaf S))
    (k : (modulePullback R S φ).obj M ⟶ N)
    (hk : IsIso ((modulePullbackDirectImageAdjunction R S φ).homEquiv M N k)) :
    let F := ringedToposTotalLeftPullback R S φ
    let J₀ := DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf R)) 0
    Function.Injective (fun ξ : L ⟶ (J₀.obj M)⟦(1 : ℤ)⟧ =>
      F.map ξ ≫ (F.commShiftIso (1 : ℤ)).hom.app (J₀.obj M) ≫
        (ringedToposSinglePullbackComparison φ 0 M ≫
          (DerivedCategory.singleFunctor _ 0).map k)⟦(1 : ℤ)⟧') := by
  have := isGE_unboundedTotalDirectImage_obj φ ((DerivedCategory.singleFunctor _ 0).obj N) 0
  exact degreeOne_shifted_evaluation_injective
    (derivedPullbackDirectImageAdjunction R S φ).derivedAdj L
    ((DerivedCategory.singleFunctor _ 0).obj M)
    (ringedToposSinglePullbackComparison φ 0 M ≫ (DerivedCategory.singleFunctor _ 0).map k)
    (isIso_homology_ringedTopos_transpose φ M N k hk)

end HodgeAtoms.Stack
