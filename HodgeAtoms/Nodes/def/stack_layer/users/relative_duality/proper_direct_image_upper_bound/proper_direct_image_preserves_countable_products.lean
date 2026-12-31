module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_k_injective_replacement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.kinjective_computation
import TauCeti.Algebra.Homology.DerivedCategory.Grothendieck
import StacksFrontier.Homology.DerivedCategory.ModelComparison
import StacksFrontier.Homology.DerivedCategory.ModelComparisonTransport

public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w v' u' p q

namespace HodgeAtoms.Stack

section

variable {C D : Type w} [SmallCategory.{w} C]
    [SmallCategory.{w} D] {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}

open scoped ZeroObject in
/-- The unbounded total direct image is a right derived functor of the degreewise module direct
image on cochain complexes. -/
private theorem exists_unit_directImage (φ : Sheaf.RingedToposMorphism R S)
    [hAdd : (Sheaf.moduleDirectImage φ).Additive]
    [HasDerivedCategory.{p} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{q} (SheafOfModules.{w} (ringCatSheaf S))] :
    ∃ α : (Sheaf.moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.unboundedTotalDirectImage φ,
      (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.unboundedTotalDirectImage φ).IsRightDerivedFunctor α
        (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) := by
  obtain ⟨_, hD, -⟩ := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.kinjective_computation φ
    (0 : CochainComplex (SheafOfModules.{w} (ringCatSheaf S)) ℤ)
  exact ⟨Functor.totalRightDerivedUnit _ DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)),
    Functor.instIsRightDerivedFunctorTotalRightDerivedTotalRightDerivedUnit _ _ _⟩

/-- The unbounded total direct image along a morphism of small ringed topoi preserves all limits
that exist in the derived category, in particular products. The derived categories may be formed
with any choice of localization. -/
@[blueprint "stack_proper_direct_image_preserves_countable_products"]
theorem unboundedTotalDirectImage_preservesLimits
    (φ : Sheaf.RingedToposMorphism R S) [hAdd : (Sheaf.moduleDirectImage φ).Additive]
    [jR : HasDerivedCategory.{p} (SheafOfModules.{w} (ringCatSheaf R))]
    [jS : HasDerivedCategory.{q} (SheafOfModules.{w} (ringCatSheaf S))] :
    Limits.PreservesLimitsOfSize.{v', u'}
      (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.unboundedTotalDirectImage φ) := by
  let iR : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R)) :=
    IsGrothendieckAbelian.hasDerivedCategory _
  let iS : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S)) :=
    IsGrothendieckAbelian.hasDerivedCategory _
  let W := HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ)
  let eS := Stacks.StacksDraft.DerivedModel.modelEquiv iS jS
  let eR := Stacks.StacksDraft.DerivedModel.modelEquiv iR jR
  let hG := Stacks.StacksDraft.DerivedModel.modelCompQIso iS jS
  obtain ⟨α₁, hα₁⟩ := @exists_unit_directImage _ _ _ _ _ _ _ _ φ hAdd jR jS
  obtain ⟨α₂, hα₂⟩ := @exists_unit_directImage _ _ _ _ _ _ _ _ φ hAdd iR iS
  have h₁ := Stacks.StacksDraft.DerivedModel.isRightDerivedFunctor_comp_isEquivalence W α₁ hG
  let c := Functor.rightDerivedNatIso _ _
    (Functor.whiskerRight α₂ eR.functor ≫ (Functor.associator _ _ _).hom)
    (Stacks.StacksDraft.DerivedModel.transportRightDerivedUnit α₁ hG) W
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _
      (Stacks.StacksDraft.DerivedModel.modelCompQIso iR jR))
  have p₁ : Limits.PreservesLimitsOfSize.{v', u'} eS.inverse :=
    eS.toAdjunction.rightAdjoint_preservesLimits
  have p₂ : Limits.PreservesLimitsOfSize.{v', u'} eR.functor :=
    eR.symm.toAdjunction.rightAdjoint_preservesLimits
  have p₃ := (@Sheaf.derivedPullbackDirectImageAdjunction _ _ _ _ _ _ R S φ
    iR iS).derivedAdj.rightAdjoint_preservesLimits
  exact Limits.preservesLimits_of_natIso (Functor.isoWhiskerLeft eS.inverse c ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight eS.counitIso _ ≪≫
    Functor.leftUnitor _)

end

end HodgeAtoms.Stack
