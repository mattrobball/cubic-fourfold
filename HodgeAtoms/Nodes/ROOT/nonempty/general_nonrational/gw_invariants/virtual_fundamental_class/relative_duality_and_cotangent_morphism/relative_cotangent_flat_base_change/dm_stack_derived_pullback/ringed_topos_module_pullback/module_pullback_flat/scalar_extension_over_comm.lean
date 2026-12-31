module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
import Mathlib.CategoryTheory.Topos.Sheaf
import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.NoncommBaseChange
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SliceSheafification
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Quasicoherent.FinitePresentationDescent
import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.sheaf_module_pullback_over_iso

public section

open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory CategoryTheory.Limits
open Stacks.NoncommChangeOfRings.Presheaf
  (extendScalars extendScalarsIsoPullback isRightAdjoint_pushforward_overId)
open Stacks.SheafOfModules.SliceSheafification (presheafOverFunctor sheafifyOverIso)

universe w

namespace CategoryTheory.Sheaf

variable {D : Type w} [Category.{w} D]
variable {K : GrothendieckTopology D}
variable {R S : Sheaf K RingCat.{w}}
variable (α : R ⟶
  ((𝟭 D).sheafPushforwardContinuous RingCat.{w} K K).obj (S))
variable [hα : (SheafOfModules.pushforward (F := 𝟭 D) (J := K) (K := K) α).IsRightAdjoint]

/-- The restriction to a slice of the extension of scalars of `M` along `α` is isomorphic to the
extension of scalars of the restriction of `M` along the induced morphism of ring sheaves on the
slice site. -/
@[blueprint "scalar_extension_over_comm_nonempty"]
theorem scalarExtension_over_comm_nonempty
    (M : SheafOfModules.{w} (R)) (X : D)
    [hh : (SheafOfModules.pushforward (F := 𝟭 (Over X)) (J := K.over X) (K := K.over X)
      ((K.overPullback RingCat.{w} X).map α ≫
        (Functor.sheafPushforwardContinuousId RingCat.{w} (K.over X)).inv.app
          ((S).over X))).IsRightAdjoint] :
    Nonempty
      ((SheafOfModules.pullback (F := 𝟭 (Over X)) (J := K.over X) (K := K.over X)
          ((K.overPullback RingCat.{w} X).map α ≫
            (Functor.sheafPushforwardContinuousId RingCat.{w} (K.over X)).inv.app
              ((S).over X))).obj
            (M.over X)
        ≅
      ((SheafOfModules.pullback (F := 𝟭 D) (J := K) (K := K) α).obj M).over X) :=
  HodgeAtoms.Stack.sheafModulePullbackOverIso R S α M X
    ((K.overPullback RingCat.{w} X).map α ≫
      (Functor.sheafPushforwardContinuousId RingCat.{w} (K.over X)).inv.app
        ((S).over X)) rfl

variable {Rcomm Scomm : Sheaf K CommRingCat.{w}}
variable (αcomm : ringCatSheaf Rcomm ⟶
  ((𝟭 D).sheafPushforwardContinuous RingCat.{w} K K).obj (ringCatSheaf Scomm))
variable [hαcomm : (SheafOfModules.pushforward (F := 𝟭 D) (J := K) (K := K) αcomm).IsRightAdjoint]

/-- The canonical isomorphism expressing that extension of scalars commutes with restriction to a
slice. -/
@[blueprint "scalar_extension_over_comm"]
noncomputable def scalarExtension_over_comm
    (M : SheafOfModules.{w} (ringCatSheaf Rcomm)) (X : D)
    [hh : (SheafOfModules.pushforward (F := 𝟭 (Over X)) (J := K.over X) (K := K.over X)
      ((K.overPullback RingCat.{w} X).map αcomm ≫
        (Functor.sheafPushforwardContinuousId RingCat.{w} (K.over X)).inv.app
          ((ringCatSheaf Scomm).over X))).IsRightAdjoint] :
    (SheafOfModules.pullback (F := 𝟭 (Over X)) (J := K.over X) (K := K.over X)
      ((K.overPullback RingCat.{w} X).map αcomm ≫
        (Functor.sheafPushforwardContinuousId RingCat.{w} (K.over X)).inv.app
          ((ringCatSheaf Scomm).over X))).obj
        (M.over X)
      ≅
    ((SheafOfModules.pullback (F := 𝟭 D) (J := K) (K := K) αcomm).obj M).over X := by
  let S := ringCatSheaf Scomm
  let β := (K.overPullback RingCat.{w} X).map αcomm ≫
    (Functor.sheafPushforwardContinuousId RingCat.{w} (K.over X)).inv.app (S.over X)
  letI : (PresheafOfModules.pushforward.{w} (F := 𝟭 D) αcomm.hom).IsRightAdjoint :=
    isRightAdjoint_pushforward_overId αcomm.hom
  letI : (PresheafOfModules.pushforward.{w} (F := 𝟭 (Over X)) β.hom).IsRightAdjoint :=
    isRightAdjoint_pushforward_overId β.hom
  let P := (extendScalars αcomm.hom).obj M.val
  let sheafify := PresheafOfModules.sheafification (R := S) (𝟙 S.obj)
  let sheafifyOver := PresheafOfModules.sheafification (R := S.over X) (𝟙 (S.over X).obj)
  let e := (extendScalarsIsoPullback αcomm.hom).app M.val
  let eOver := (extendScalarsIsoPullback β.hom).app (M.over X).val
  have pointwise : (extendScalars β.hom).obj (M.over X).val ≅
      (presheafOverFunctor S X).obj P :=
    PresheafOfModules.isoMk (fun _ => Iso.refl _) (fun _ _ _ => by rfl)
  exact (SheafOfModules.pullbackIso β).app (M.over X) ≪≫
    sheafifyOver.mapIso eOver.symm ≪≫ sheafifyOver.mapIso pointwise ≪≫
    sheafifyOverIso S X P ≪≫
    (SheafOfModules.overFunctor S X).mapIso
      (sheafify.mapIso e ≪≫ ((SheafOfModules.pullbackIso αcomm).app M).symm)

end CategoryTheory.Sheaf
