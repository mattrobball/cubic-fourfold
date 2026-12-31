module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.sheaf_module_pullback_over_iso

@[expose] public section

open CategoryTheory

namespace HodgeAtoms.Stack

universe w

/-- Scalar extension of a locally free sheaf of modules along a morphism of ring sheaves on a
fixed site is locally free. -/
@[blueprint "sheaf_of_modules_pullback_is_locally_free"]
theorem sheafOfModulesPullback_isLocallyFree
    {D : Type w} [Category.{w} D]
    {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ Y : D, HasWeakSheafify (K.over Y) AddCommGrpCat.{w}]
    [∀ Y : D, (K.over Y).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R' S : Sheaf K RingCat.{w})
    (α : R' ⟶ S)
    [(PresheafOfModules.pushforward.{w} (F := 𝟭 D) α.hom).IsRightAdjoint]
    [(SheafOfModules.pushforward (F := 𝟭 D) (J := K) (K := K) α).IsRightAdjoint]
    (M : SheafOfModules.{w} R')
    (hM : SheafOfModules.isLocallyFree R' M) :
    SheafOfModules.isLocallyFree S
      ((SheafOfModules.pullback (F := 𝟭 D) (J := K) (K := K) α).obj M) := by
  obtain ⟨q, hq⟩ := hM.exists_isLocallyFreeData
  -- the slice ring map and its right-adjoint instance, as in the rank-one case
  let beta (i : q.I) :
      R'.over (q.X i) ⟶
        (((𝟭 (Over (q.X i))).sheafPushforwardContinuous RingCat.{w}
          (K.over (q.X i)) (K.over (q.X i))).obj (S.over (q.X i))) :=
    ((K.overPullback RingCat.{w} (q.X i)).map α) ≫
      (Functor.sheafPushforwardContinuousId RingCat.{w} (K.over (q.X i))).inv.app
        (S.over (q.X i))
  let (i : q.I) :
      (SheafOfModules.pushforward (F := 𝟭 (Over (q.X i)))
        (J := K.over (q.X i)) (K := K.over (q.X i)) (beta i)).IsRightAdjoint := by
    let : (PresheafOfModules.pushforward (F := 𝟭 (Over (q.X i))) (beta i).hom).IsRightAdjoint :=
      Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
        (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 (Over (q.X i))) (beta i).hom)
    exact (SheafOfModules.PullbackConstruction.adjunction.{w}
      (F := 𝟭 (Over (q.X i))) (J := K.over (q.X i)) (K := K.over (q.X i))
      (beta i)).isRightAdjoint
  have hbeta_eq (i : q.I) :
      beta i = (K.overPullback RingCat.{w} (q.X i)).map α ≫
        (Functor.sheafPushforwardContinuousId RingCat.{w} (K.over (q.X i))).inv.app
          (S.over (q.X i)) := rfl
  -- restriction to a slice commutes with scalar extension
  let e (i : q.I) := Classical.choice
    (HodgeAtoms.Stack.sheafModulePullbackOverIso R' S α M (q.X i) (beta i) (hbeta_eq i))
  -- the generating sections of the scalar extension over each chart
  let gen (i : q.I) :
      (((SheafOfModules.pullback (F := 𝟭 D) (J := K) (K := K) α).obj M).over (q.X i)).GeneratingSections :=
    (SheafOfModules.free.generatingSections
      (R := S.over (q.X i)) ((q.generators i).I)).equivOfIso
      ((((SheafOfModules.pullbackObjFreeIso (beta i) _).symm ≪≫
        (SheafOfModules.pullback (F := 𝟭 (Over (q.X i))) (J := K.over (q.X i))
          (K := K.over (q.X i)) (beta i)).mapIso (asIso (q.generators i).π))) ≪≫ (e i))
  let q' : ((SheafOfModules.pullback (F := 𝟭 D) (J := K) (K := K) α).obj M).LocalGeneratorsData :=
    { I := q.I
      X := q.X
      coversTop := q.coversTop
      generators := gen }
  have : q'.IsLocallyFreeData := ⟨fun i => inferInstance⟩
  exact q'.isLocallyFree

end HodgeAtoms.Stack
