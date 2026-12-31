module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_public.moduleInverseImage
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous

@[expose] public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- The composite module inverse image and identity-site pullback is left adjoint
 to the existing direct image for a ringed-topos morphism. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image_adjunction"]
theorem moduleDirectImageAdjunction
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S) :
    ∃ (hPush :
      (SheafOfModules.pushforward
        ((sheafCompose K (forget₂ CommRingCat RingCat.{w})).map φ.structureMap ≫
          (Functor.sheafPushforwardContinuousId RingCat.{w} K).inv.app
            (ringCatSheaf S))).IsRightAdjoint),
      letI :
        (SheafOfModules.pushforward
          ((sheafCompose K (forget₂ CommRingCat RingCat.{w})).map φ.structureMap ≫
            (Functor.sheafPushforwardContinuousId RingCat.{w} K).inv.app
              (ringCatSheaf S))).IsRightAdjoint := hPush
      Nonempty
        (moduleInverseImage φ.geometric R ⋙
          SheafOfModules.pullback (F := 𝟭 D) (J := K) (K := K)
            ((sheafCompose K (forget₂ CommRingCat RingCat.{w})).map φ.structureMap ≫
              (Functor.sheafPushforwardContinuousId RingCat.{w} K).inv.app
                (ringCatSheaf S)) ⊣
          moduleDirectImage φ) := by
  let α :=
    (sheafCompose K (forget₂ CommRingCat RingCat.{w})).map φ.structureMap ≫
      (Functor.sheafPushforwardContinuousId RingCat.{w} K).inv.app (ringCatSheaf S)
  let hPre : (PresheafOfModules.pushforward α.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward α.hom
  exact ⟨SheafOfModules.instIsRightAdjointPushforward α,
    ⟨modulePullbackDirectImageAdjunction R S φ⟩⟩




end CategoryTheory.Sheaf
