module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_isQuasicoherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat.scalar_extension_isQuasicoherent

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- Ordinary module pullback along the étale-to-Zariski change of ringed topoi of a
scheme preserves quasi-coherence: a quasi-coherent module on the universe-lifted
Zariski site pulls back to a quasi-coherent module on the small étale site. -/
@[blueprint "etale_zariski_pullback_isQuasicoherent"]
theorem etaleZariskiPullbackIsQuasicoherent (P : Scheme.{u})
    (M : SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} P).1))
    (hM : SheafOfModules.isQuasicoherent
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} P).1) M) :
    SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor))
      ((Sheaf.modulePullback _ _ (etaleZariskiRingedToposMorphism P)).obj M) := by
  let φ := etaleZariskiRingedToposMorphism P
  have h1 := CategoryTheory.Sheaf.moduleInverseImage_isQuasicoherent φ.geometric
    (zariskiLiftedCommRingSheaf.{u, u + 1} P).1 M hM
  let α := (sheafCompose _ (forget₂ CommRingCat RingCat.{u + 1})).map φ.structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u + 1} _).inv.app
      (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor))
  letI : (PresheafOfModules.pushforward.{u + 1} (F := 𝟭 _) α.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 _) α.hom)
  letI := (SheafOfModules.PullbackConstruction.adjunction.{u + 1}
    (F := 𝟭 _) (J := _) (K := _) α).isRightAdjoint
  have h2 := CategoryTheory.Sheaf.scalarExtension_isQuasicoherent α
    ((CategoryTheory.Sheaf.moduleInverseImage φ.geometric
      (zariskiLiftedCommRingSheaf.{u, u + 1} P).1).obj M) h1
  exact h2

end HodgeAtoms.SchemeEtaleZariski
