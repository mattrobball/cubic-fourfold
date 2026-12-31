module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat.module_inverse_image_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.etale_perfect_of_scheme_cover_realization.zariskiOpenImmersion_structureMap_isIso
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingedToposPullbackLowerShriek

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry
open HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

/-- Module pullback along the morphism of lifted Zariski ringed topoi induced by an open
immersion preserves finite limits. -/
@[blueprint "zariskiOpenImmersion_modulePullback_exact"]
theorem zariskiOpenImmersion_modulePullback_preservesFiniteLimits
    {V T : Scheme.{0}} (j : V ⟶ T) [IsOpenImmersion j] :
    PreservesFiniteLimits (Sheaf.modulePullback
      (zariskiLiftedCommRingSheaf.{0, 1} T).1
      (zariskiLiftedCommRingSheaf.{0, 1} V).1
      (zariskiLiftedRingedToposMorphism.{0, 1} j)) := by
  haveI hStruct : IsIso (zariskiLiftedRingedToposMorphism.{0, 1} j).structureMap :=
    zariskiLiftedRingedToposMorphism_structureMap_isIso j
  let αz :=
    (sheafCompose _ (forget₂ CommRingCat RingCat.{1})).map
      (zariskiLiftedRingedToposMorphism.{0, 1} j).structureMap ≫
      (Functor.sheafPushforwardContinuousId RingCat.{1} _).inv.app
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} V).1)
  haveI hαz : IsIso αz := by
    dsimp only [αz]
    infer_instance
  haveI hlimInv : PreservesFiniteLimits
      (Sheaf.moduleInverseImage
        (zariskiLiftedRingedToposMorphism.{0, 1} j).geometric
        (zariskiLiftedCommRingSheaf.{0, 1} T).1) :=
    (Sheaf.moduleInverseImage_exact _ _).1
  haveI hpush : (SheafOfModules.pushforward.{1} (F := 𝟭 _) αz).IsEquivalence :=
    Stacks.SheafOfModules.isEquivalence_restrictScalars αz
  haveI hpull : (SheafOfModules.pullback.{1} αz).IsEquivalence :=
    (SheafOfModules.pullbackPushforwardAdjunction.{1} αz).isEquivalence_left_of_isEquivalence_right
  change PreservesFiniteLimits
    (Sheaf.moduleInverseImage
        (zariskiLiftedRingedToposMorphism.{0, 1} j).geometric
        (zariskiLiftedCommRingSheaf.{0, 1} T).1 ⋙
      SheafOfModules.pullback αz)
  infer_instance

end HodgeAtoms
