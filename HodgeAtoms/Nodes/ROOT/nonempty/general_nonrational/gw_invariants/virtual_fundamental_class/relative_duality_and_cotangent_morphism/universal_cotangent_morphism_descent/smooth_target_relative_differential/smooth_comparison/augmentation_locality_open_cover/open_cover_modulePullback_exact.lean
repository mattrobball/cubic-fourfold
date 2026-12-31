module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.scheme_stack_map_representable_flat
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.representable_flat_induces_ringed_topos_flat
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

local notation "EtaleRing" X:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

/-- The module pullback along the ringed-topos morphism induced by an open immersion
of schemes is exact: it preserves finite limits and finite colimits. Left exactness
comes from the exactness of the module inverse image and the flatness of the structure
sheaf of the open subscheme over the restriction of the ambient structure sheaf
(for an open immersion the structure-sheaf map is an isomorphism); right exactness
holds because both factors are left adjoints. -/
@[blueprint "smooth_etale_cotangent_comparison.augmentation_is_iso.locality.open_cover_modulePullback_exact"]
theorem dmEtaleOpenImmersionModulePullback_exact {Y : Scheme.{u}} (hY : IsDeligneMumford (schemeStack Y))
    {V : Y.Opens} (hVdm : IsDeligneMumford (schemeStack V.toScheme)) :
    PreservesFiniteLimits (Sheaf.modulePullback
      (EtaleRing (schemeStack Y)) (EtaleRing (schemeStack V.toScheme))
      (inducedEtaleRingedToposMorphism
        (HodgeAtoms.schemeStackMap (V.ι : V.toScheme ⟶ Y) :
          StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack Y)) hY hVdm)) ∧
    PreservesFiniteColimits (Sheaf.modulePullback
      (EtaleRing (schemeStack Y)) (EtaleRing (schemeStack V.toScheme))
      (inducedEtaleRingedToposMorphism
        (HodgeAtoms.schemeStackMap (V.ι : V.toScheme ⟶ Y) :
          StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack Y)) hY hVdm)) := by
  let φ := inducedEtaleRingedToposMorphism
    (HodgeAtoms.schemeStackMap (V.ι : V.toScheme ⟶ Y) :
      StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack Y)) hY hVdm
  let α := (sheafCompose (etaleTopology (schemeStack V.toScheme).toSchPseudofunctor)
      (forget₂ CommRingCat RingCat.{u + 1})).map φ.structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u + 1}
      (etaleTopology (schemeStack V.toScheme).toSchPseudofunctor)).inv.app
      (ringCatSheaf (EtaleRing (schemeStack V.toScheme)))
  let : (PresheafOfModules.pushforward.{u + 1} (F := 𝟭 _) α.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward α.hom
  let : (SheafOfModules.pushforward.{u + 1} α).IsRightAdjoint :=
    SheafOfModules.instIsRightAdjointPushforward α
  have hRep := HodgeAtoms.Stack.schemeStackMap_representableFlat (V.ι : V.toScheme ⟶ Y)
  have hFlat := HodgeAtoms.Stack.representableFlat_induces_ringedToposFlat
    (HodgeAtoms.schemeStackMap (V.ι : V.toScheme ⟶ Y)) hY hVdm hRep
  exact (Sheaf.modulePullback_preserves_flat
    (EtaleRing (schemeStack Y)) (EtaleRing (schemeStack V.toScheme)) φ).2 hFlat

end HodgeAtoms.Stack
