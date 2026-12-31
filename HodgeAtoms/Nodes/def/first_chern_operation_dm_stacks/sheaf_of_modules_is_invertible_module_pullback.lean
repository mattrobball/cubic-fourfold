module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.module_inverse_image_is_invertible
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.sheaf_of_modules_pullback_is_invertible

@[expose] public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

/-- Module pullback along a morphism of ringed topoi preserves invertibility of a sheaf of
modules. -/
@[blueprint "sheaf_of_modules_is_invertible_module_pullback"]
theorem isInvertible_modulePullback
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{w}]
    [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ Y : D, HasWeakSheafify (K.over Y) AddCommGrpCat.{w}]
    [∀ Y : D, (K.over Y).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : CategoryTheory.Sheaf.RingedToposMorphism R S)
    (M : SheafOfModules.{w} (ringCatSheaf R))
    [hM : TauCeti.SheafOfModules.IsInvertible M] :
    TauCeti.SheafOfModules.IsInvertible
      ((CategoryTheory.Sheaf.modulePullback R S φ).obj M) := by
  let α := (sheafCompose K (forget₂ CommRingCat RingCat.{w})).map φ.structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{w} K).inv.app (ringCatSheaf S)
  letI : (PresheafOfModules.pushforward.{w} (F := 𝟭 D) α.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 D) α.hom)
  letI := (SheafOfModules.PullbackConstruction.adjunction.{w}
    (F := 𝟭 D) (J := K) (K := K) α).isRightAdjoint
  have h1 : TauCeti.SheafOfModules.IsInvertible
      ((CategoryTheory.Sheaf.moduleInverseImage φ.geometric R).obj M) :=
    HodgeAtoms.Stack.moduleInverseImage_isInvertible φ.geometric R M
  have h2 : TauCeti.SheafOfModules.IsInvertible
      ((SheafOfModules.pullback.{w}
        (F := 𝟭 D) (J := K) (K := K) α).obj
        ((CategoryTheory.Sheaf.moduleInverseImage φ.geometric R).obj M)) := by
    haveI := h1
    exact HodgeAtoms.Stack.sheafOfModulesPullback_isInvertible _ _ _ _
  have hdef : (CategoryTheory.Sheaf.modulePullback R S φ).obj M =
      (SheafOfModules.pullback.{w}
        (F := 𝟭 D) (J := K) (K := K) α).obj
        ((CategoryTheory.Sheaf.moduleInverseImage φ.geometric R).obj M) := by
    rfl
  rw [hdef]
  exact h2

end HodgeAtoms.Stack
