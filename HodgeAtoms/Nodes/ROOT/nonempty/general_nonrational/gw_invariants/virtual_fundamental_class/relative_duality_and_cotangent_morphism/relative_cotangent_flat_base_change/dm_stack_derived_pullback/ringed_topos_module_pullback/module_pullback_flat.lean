module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat.inverse_image_preserves_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat.scalar_extension_preserves_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat.module_inverse_image_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat.scalar_extension_left_exact_of_flat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.morphism_pair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_public.moduleInverseImage

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Pullback along a ringed-topos morphism preserves flat module sheaves. If the target
structure sheaf is flat over the inverse-image structure sheaf, the composite pullback
functor is exact. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat"]
theorem modulePullback_preserves_flat
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S)
    [instSheafPushforward :
      (SheafOfModules.pushforward
        ((sheafCompose K (forget₂ CommRingCat RingCat.{w})).map φ.structureMap ≫
          (Functor.sheafPushforwardContinuousId RingCat.{w} K).inv.app
            (ringCatSheaf S))).IsRightAdjoint] :
    (∀ M : SheafOfModules.{w} (ringCatSheaf R),
      Flat R M →
        Flat S ((SheafOfModules.pullback (F := 𝟭 D) (J := K) (K := K)
          (((sheafCompose K (forget₂ CommRingCat RingCat.{w})).map φ.structureMap ≫
            (Functor.sheafPushforwardContinuousId RingCat.{w} K).inv.app
              (ringCatSheaf S)))).obj
          ((moduleInverseImage φ.geometric R).obj M))) ∧
    (Flat ((ringedInverseImage φ.geometric).obj R)
        ((SheafOfModules.pushforward
          (((sheafCompose K (forget₂ CommRingCat RingCat.{w})).map φ.structureMap ≫
            (Functor.sheafPushforwardContinuousId RingCat.{w} K).inv.app
              (ringCatSheaf S)))).obj
          (SheafOfModules.unit (ringCatSheaf S))) →
      PreservesFiniteLimits
        ((moduleInverseImage φ.geometric R) ⋙
          SheafOfModules.pullback (F := 𝟭 D) (J := K) (K := K)
            (((sheafCompose K (forget₂ CommRingCat RingCat.{w})).map φ.structureMap ≫
              (Functor.sheafPushforwardContinuousId RingCat.{w} K).inv.app
                (ringCatSheaf S)))) ∧
      PreservesFiniteColimits
        ((moduleInverseImage φ.geometric R) ⋙
          SheafOfModules.pullback (F := 𝟭 D) (J := K) (K := K)
            (((sheafCompose K (forget₂ CommRingCat RingCat.{w})).map φ.structureMap ≫
              (Functor.sheafPushforwardContinuousId RingCat.{w} K).inv.app
                (ringCatSheaf S))))) := by
  -- ψRing is α as a map of underlying ring sheaves. Appending the identity
  -- comparison makes it the input Mathlib's pullback expects.
  let ψRing : ringCatSheaf ((ringedInverseImage φ.geometric).obj R) ⟶ ringCatSheaf S :=
    (sheafCompose K (forget₂ CommRingCat RingCat.{w})).map φ.structureMap
  let ψ := ψRing ≫ (Functor.sheafPushforwardContinuousId RingCat.{w} K).inv.app (ringCatSheaf S)
  let Finv := moduleInverseImage φ.geometric R
  let E := SheafOfModules.pullback (F := 𝟭 D) (J := K) (K := K) ψ
  refine ⟨fun M hM => ?_, fun hFlatS => ?_⟩
  · exact scalarExtension_preserves_flat ψRing
      (inverseImage_preserves_flat φ.geometric R M hM)
  · have hInv := moduleInverseImage_exact φ.geometric R
    have hExtLim : PreservesFiniteLimits E :=
      scalarExtension_preservesFiniteLimits_of_flat ψRing hFlatS
    have hExtColim : PreservesFiniteColimits E := by
      infer_instance
    have hInvLim : PreservesFiniteLimits Finv := hInv.1
    have hInvColim : PreservesFiniteColimits Finv := hInv.2
    exact ⟨inferInstance, inferInstance⟩

end CategoryTheory.Sheaf
