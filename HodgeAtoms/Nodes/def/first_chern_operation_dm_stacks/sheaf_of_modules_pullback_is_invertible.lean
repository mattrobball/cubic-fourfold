module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.LocalTriviality
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.sheaf_module_pullback_over_iso

@[expose] public section

open CategoryTheory

namespace HodgeAtoms.Stack

universe w

/-- Pullback of sheaves of modules along a morphism of ring sheaves preserves invertibility. -/
@[blueprint "sheaf_of_modules_pullback_is_invertible"]
theorem sheafOfModulesPullback_isInvertible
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
    [hM : TauCeti.SheafOfModules.IsInvertible M] :
    TauCeti.SheafOfModules.IsInvertible
      ((SheafOfModules.pullback (F := 𝟭 D) (J := K) (K := K) α).obj M) := by
  let t : TauCeti.SheafOfModules.LocalTrivializations M :=
    TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M
  let beta (i : t.I) :
      R'.over (t.X i) ⟶
        (((𝟭 (Over (t.X i))).sheafPushforwardContinuous RingCat.{w}
          (K.over (t.X i)) (K.over (t.X i))).obj (S.over (t.X i))) :=
    ((K.overPullback RingCat.{w} (t.X i)).map α) ≫
      (Functor.sheafPushforwardContinuousId RingCat.{w} (K.over (t.X i))).inv.app
        (S.over (t.X i))
  letI (i : t.I) :
      (SheafOfModules.pushforward (F := 𝟭 (Over (t.X i)))
        (J := K.over (t.X i)) (K := K.over (t.X i)) (beta i)).IsRightAdjoint := by
    letI : (PresheafOfModules.pushforward (F := 𝟭 (Over (t.X i))) (beta i).hom).IsRightAdjoint :=
      Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
        (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 (Over (t.X i))) (beta i).hom)
    exact (SheafOfModules.PullbackConstruction.adjunction.{w}
      (F := 𝟭 (Over (t.X i))) (J := K.over (t.X i)) (K := K.over (t.X i))
      (beta i)).isRightAdjoint
  have hbeta_eq (i : t.I) :
      beta i = (K.overPullback RingCat.{w} (t.X i)).map α ≫
        (Functor.sheafPushforwardContinuousId RingCat.{w} (K.over (t.X i))).inv.app
          (S.over (t.X i)) := rfl
  let t' : TauCeti.SheafOfModules.LocalTrivializations
      ((SheafOfModules.pullback (F := 𝟭 D) (J := K) (K := K) α).obj M) :=
    { I := t.I
      X := t.X
      coversTop := t.coversTop
      iso i := by
        let hcomp := Classical.choice
          (HodgeAtoms.Stack.sheafModulePullbackOverIso R' S α M (t.X i)
            (beta i) (hbeta_eq i))
        exact (SheafOfModules.pullbackObjFreeIso (beta i) PUnit).symm ≪≫
          (SheafOfModules.pullback (beta i)).mapIso (t.iso i) ≪≫ hcomp }
  exact t'.isInvertible

end HodgeAtoms.Stack
