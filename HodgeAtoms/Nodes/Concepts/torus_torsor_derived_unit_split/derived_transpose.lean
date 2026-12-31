module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.adjunction_split
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.single_zero_transpose

public section

open CategoryTheory Limits CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false

theorem derivedTranspose_splitMono_of_unit
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S) [(moduleDirectImage φ).Additive]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    (O : SheafOfModules.{w} (ringCatSheaf R))
    (hv : ∀ q : ℤ, 0 < q → IsZero
      ((HomologicalComplexUpToQuasiIso.homologyFunctor
          (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ) q).obj
        ((unboundedTotalDirectImage φ).obj
          ((DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf S)) 0).obj
            ((modulePullback R S φ).obj O)))))
    {oneR : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))}
    {oneS : DerivedCategory (SheafOfModules.{w} (ringCatSheaf S))}
    (uR : oneR ≅ (DerivedCategory.singleFunctor _ 0).obj O)
    (ε : oneS ≅ (ringedToposTotalLeftPullback R S φ).obj oneR)
    (h : Nonempty (SplitMono ((modulePullbackDirectImageAdjunction R S φ).unit.app O))) :
    Nonempty (SplitMono
      ((derivedPullbackDirectImageAdjunction R S φ).derivedAdj.homEquiv oneR oneS ε.inv)) := by
  obtain ⟨e, he⟩ := exists_directImage_single_iso φ ((modulePullback R S φ).obj O) hv
  exact adjunction_split_of_unit (DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf R)) 0)
    (DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf S)) 0)
    (modulePullbackDirectImageAdjunction R S φ)
    (derivedPullbackDirectImageAdjunction R S φ).derivedAdj uR ε
    (ringedToposSinglePullbackComparison φ 0 O) e (he O) h

end HodgeAtoms.Stack
