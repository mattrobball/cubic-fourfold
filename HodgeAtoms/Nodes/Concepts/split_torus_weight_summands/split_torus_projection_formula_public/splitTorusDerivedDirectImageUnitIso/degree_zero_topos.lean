module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.single_zero_transpose
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedDirectImageUnitIso.degree_zero_unit
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# The derived direct image of the unit along a morphism of ringed topoi, computed in degree zero
-/

public section

open CategoryTheory Limits CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

universe w

set_option backward.isDefEq.respectTransparency false

/-- Let `φ` be a morphism of ringed topoi, `O` a module on its base and `N` its pullback. Assume that
the derived pullback of `O` in degree zero is `N` in degree zero and that `N` has no higher direct
images. If maps `ι i : O ⟶ G` identify `G` with `φ_* N` in such a way that `ι i` is the transpose of
an endomorphism `t i` of `N`, then the derived direct image of `N` is `G` in degree zero, and `ι i`
corresponds to the derived transpose of any endomorphism `χ i` of a module `O'` which commutes with
`t i` along all maps `N ⟶ O'`. -/
@[blueprint "derived_direct_image_unit_of_degree_zero"]
theorem exists_derivedDirectImage_unit_iso
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S) [(moduleDirectImage φ).Additive]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    (O G : SheafOfModules.{w} (ringCatSheaf R)) (O' : SheafOfModules.{w} (ringCatSheaf S))
    (hv : ∀ q : ℤ, 0 < q → IsZero
      ((HomologicalComplexUpToQuasiIso.homologyFunctor
          (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ) q).obj
        ((unboundedTotalDirectImage φ).obj
          ((DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf S)) 0).obj
            ((modulePullback R S φ).obj O)))))
    (hc : IsIso (HodgeAtoms.Stack.ringedToposSinglePullbackComparison φ 0 O))
    {oneR : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))}
    {oneS : DerivedCategory (SheafOfModules.{w} (ringCatSheaf S))}
    (uR : oneR ≅ (DerivedCategory.singleFunctor _ 0).obj O)
    (uS : oneS ≅ (DerivedCategory.singleFunctor _ 0).obj O')
    (ε : oneS ≅ (ringedToposTotalLeftPullback R S φ).obj oneR)
    {I : Type*} (ι : I → (O ⟶ G))
    (t : I → ((modulePullback R S φ).obj O ⟶ (modulePullback R S φ).obj O)) (χ : I → (O' ⟶ O'))
    (hcomm : ∀ (a : (modulePullback R S φ).obj O ⟶ O') (i : I), t i ≫ a = a ≫ χ i)
    (m : G ≅ (moduleDirectImage φ).obj ((modulePullback R S φ).obj O))
    (hm : ∀ i, ι i ≫ m.hom =
      (modulePullbackDirectImageAdjunction R S φ).homEquiv O ((modulePullback R S φ).obj O) (t i)) :
    ∃ e : (unboundedTotalDirectImage φ).obj oneS ≅ (DerivedCategory.singleFunctor _ 0).obj G,
      ∀ i, (DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf R)) 0).map (ι i) ≫
          e.inv =
        uR.inv ≫ (derivedPullbackDirectImageAdjunction R S φ).derivedAdj.homEquiv oneR oneS
          (ε.inv ≫ uS.hom ≫
            (DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf S)) 0).map (χ i) ≫
              uS.inv) := by
  obtain ⟨e₁, he₁⟩ := exists_directImage_single_iso φ ((modulePullback R S φ).obj O) hv
  exact exists_directImage_unit_iso
    (DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf R)) 0)
    (DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf S)) 0)
    (derivedPullbackDirectImageAdjunction R S φ).derivedAdj uR uS ε
    (HodgeAtoms.Stack.ringedToposSinglePullbackComparison φ 0 O) e₁
    (fun k => (modulePullbackDirectImageAdjunction R S φ).homEquiv O _ k) (he₁ O)
    ι t χ hcomm m hm

end HodgeAtoms
