module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Sites.CoverLifting
import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposModuleRestriction
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposRingImageAdjunction
import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.sheaf_module_over_right_adjoint_restrict_scalars
import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.sheaf_module_pullback_over_iso_pull
public section

open CategoryTheory
open Stacks.Sheaves.ToposPullback Stacks.Sheaves.ToposPushforward
open Stacks.Sheaves.RingedToposModules

namespace HodgeAtoms.Stack

universe w

private theorem overFunctorIsLeftAdjoint {D : Type w} [Category.{w} D]
    {K : GrothendieckTopology D} (O : Sheaf K RingCat.{w}) (X : D) :
    (SheafOfModules.overFunctor.{w} O X).IsLeftAdjoint := by
  let f : Stacks.MorphismOfTopoi (Sheaf (K.over X) (Type w)) (Sheaf K (Type w)) :=
    { inverseImage := (Over.forget X).sheafPushforwardContinuous (Type w) (K.over X) K
      pushforward := (Over.forget X).sheafPushforwardCocontinuous (Type w) (K.over X) K
      adj := (Over.forget X).sheafAdjunctionCocontinuous (Type w) (K.over X) K
      preservesFiniteLimits := inferInstance }
  let rO : inverseImageRingSheaf f O ≅ O.over X :=
    restrictionRingIso (K.over X) K (Over.forget X) O
  let restrictId (R : Sheaf (K.over X) RingCat.{w}) :
      SheafOfModules.restrictScalars.{w} (𝟙 R) ≅ 𝟭 (SheafOfModules.{w} R) :=
    NatIso.ofComponents
      (fun M => (SheafOfModules.fullyFaithfulForget _).preimageIso
        (PresheafOfModules.isoMk
          (fun U =>
            { hom := ModuleCat.ofHom
                (X := ((SheafOfModules.restrictScalars (𝟙 R)).obj M).val.obj U)
                (Y := M.val.obj U)
                { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
              inv := ModuleCat.ofHom
                (X := M.val.obj U)
                (Y := ((SheafOfModules.restrictScalars (𝟙 R)).obj M).val.obj U)
                { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
              hom_inv_id := rfl
              inv_hom_id := rfl })
          (fun _ _ _ => rfl)))
      (fun _ => rfl)
  let restrictComp {R₁ R₂ R₃ : Sheaf (K.over X) RingCat.{w}} (g₁ : R₁ ⟶ R₂) (g₂ : R₂ ⟶ R₃) :
      SheafOfModules.restrictScalars.{w} g₂ ⋙ SheafOfModules.restrictScalars.{w} g₁ ≅
        SheafOfModules.restrictScalars.{w} (g₁ ≫ g₂) :=
    NatIso.ofComponents
      (fun M => (SheafOfModules.fullyFaithfulForget _).preimageIso
        (PresheafOfModules.isoMk
          (fun U =>
            { hom := ModuleCat.ofHom
                (X := ((SheafOfModules.restrictScalars g₁).obj
                  ((SheafOfModules.restrictScalars g₂).obj M)).val.obj U)
                (Y := ((SheafOfModules.restrictScalars (g₁ ≫ g₂)).obj M).val.obj U)
                { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
              inv := ModuleCat.ofHom
                (X := ((SheafOfModules.restrictScalars (g₁ ≫ g₂)).obj M).val.obj U)
                (Y := ((SheafOfModules.restrictScalars g₁).obj
                  ((SheafOfModules.restrictScalars g₂).obj M)).val.obj U)
                { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
              hom_inv_id := rfl
              inv_hom_id := rfl })
          (fun _ _ _ => rfl)))
      (fun _ => rfl)
  let eqO : SheafOfModules.{w} (O.over X) ≌ SheafOfModules.{w} (inverseImageRingSheaf f O) :=
    CategoryTheory.Equivalence.mk
      (SheafOfModules.restrictScalars.{w} rO.hom)
      (SheafOfModules.restrictScalars.{w} rO.inv)
      ((restrictId (O.over X)).symm ≪≫
        eqToIso (congrArg SheafOfModules.restrictScalars.{w} rO.inv_hom_id.symm) ≪≫
        (restrictComp rO.inv rO.hom).symm)
      (restrictComp rO.hom rO.inv ≪≫
        eqToIso (congrArg SheafOfModules.restrictScalars.{w} rO.hom_inv_id) ≪≫
        restrictId (inverseImageRingSheaf f O))
  have hL : inverseImageModules f O ⋙ eqO.inverse ≅ SheafOfModules.overFunctor.{w} O X :=
    Functor.isoWhiskerRight (restrictionModuleIso (K.over X) K (Over.forget X) O) eqO.inverse ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (SheafOfModules.overFunctor.{w} O X) eqO.unitIso.symm ≪≫
      Functor.rightUnitor _
  exact (((inverseImageAdjDirectImageModules f O).comp eqO.symm.toAdjunction).ofNatIsoLeft
    hL).isLeftAdjoint

/-- Scalar extension of a sheaf of modules commutes with restriction to a slice site. -/
@[blueprint "sheaf_module_pullback_over_iso"]
theorem sheafModulePullbackOverIso
    {D : Type w} [Category.{w} D]
    {K : GrothendieckTopology D}
    (R' S : Sheaf K RingCat.{w})
    (α : R' ⟶ S)
    [(SheafOfModules.pushforward (F := 𝟭 D) (J := K) (K := K) α).IsRightAdjoint]
    (M : SheafOfModules.{w} R')
    (X : D)
    (β : R'.over X ⟶
      ((𝟭 (Over X)).sheafPushforwardContinuous RingCat.{w} (K.over X) (K.over X)).obj
        (S.over X))
    [hβ : (SheafOfModules.pushforward (F := 𝟭 (Over X)) (J := K.over X)
      (K := K.over X) β).IsRightAdjoint]
    (hβ_eq : β =
      (K.overPullback RingCat.{w} X).map α ≫
        (Functor.sheafPushforwardContinuousId RingCat.{w} (K.over X)).inv.app (S.over X)) :
    Nonempty ((SheafOfModules.pullback (F := 𝟭 (Over X)) (J := K.over X)
        (K := K.over X) β).obj ((SheafOfModules.overFunctor R' X).obj M) ≅
      ((SheafOfModules.pullback (F := 𝟭 D) (J := K) (K := K) α).obj M).over X) := by
  obtain ⟨JR, ⟨adjR⟩⟩ := (overFunctorIsLeftAdjoint R' X).exists_rightAdjoint
  obtain ⟨JS, ⟨adjS⟩⟩ := (overFunctorIsLeftAdjoint S X).exists_rightAdjoint
  obtain ⟨⟨adjα⟩, ⟨adjβ⟩⟩ := sheafModulePullbackOverIsoPull R' S α X β
  obtain ⟨e⟩ := sheafModuleOverRightAdjointRestrictScalars α X adjR adjS
  have ePush :
      SheafOfModules.pushforward.{w} (F := 𝟭 (Over X)) (J := K.over X)
          (K := K.over X) β ⋙ JR ≅
        JS ⋙ SheafOfModules.pushforward.{w} (F := 𝟭 D) (J := K) (K := K) α := by
    rw [hβ_eq]
    exact e
  exact ⟨((conjugateIsoEquiv (adjα.comp adjS) (adjR.comp adjβ)).symm ePush.symm).app M⟩

end HodgeAtoms.Stack
