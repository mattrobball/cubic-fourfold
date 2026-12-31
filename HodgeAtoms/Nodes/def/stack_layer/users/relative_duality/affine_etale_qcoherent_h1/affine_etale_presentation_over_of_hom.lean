module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction

public section

open CategoryTheory Limits

namespace HodgeAtoms.Stack

universe v in
/-- On a small site, a global presentation of the restriction of a sheaf of modules `M` to an
object `Y` restricts along any `g : Z ⟶ Y` to a global presentation of `M.over Z`. -/
@[blueprint "def.stack_layer.users.relative_duality.affine_etale_qcoherent_h1.affine_etale_presentation_over_of_hom"]
theorem affineEtalePresentationOverOfHom {C : Type v} [SmallCategory C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{v}}
    [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
    [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{v}]
    [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{v}]
    (M : SheafOfModules.{v} R) {Z Y : C} (g : Z ⟶ Y) (P : (M.over Y).Presentation) :
    Nonempty (M.over Z).Presentation := by
  have hφ : (Sheaf.pushforwardOverMapIso R g).inv = 𝟙 _ := by
    ext1
    rfl
  have hP : PreservesColimitsOfSize.{v, v}
      (SheafOfModules.pushforward.{v} (J := J.over Z) (K := J.over Y) (F := Over.map g)
        (S := R.over Z) (R := R.over Y) (𝟙 _)) := by
    have hPSh : PreservesColimitsOfSize.{v, v}
        (PresheafOfModules.pushforward.{v} (F := Over.map g)
          (TauCeti.SheafOfModules.pushforwardRingIso
            (J := J.over Z) (K := J.over Y) (Over.map g) (R.over Y)).inv) := by
      constructor
      intro K _
      constructor
      intro D
      refine ⟨fun {c} hc ↦ ⟨PresheafOfModules.evaluationJointlyReflectsColimits _ _ fun W ↦ ?_⟩⟩
      exact isColimitOfPreserves
        (PresheafOfModules.evaluation (R.over Y).obj ((Over.map g).op.obj W) ⋙
          ModuleCat.restrictScalars
            ((TauCeti.SheafOfModules.pushforwardRingIso
              (J := J.over Z) (K := J.over Y) (Over.map g) (R.over Y)).inv.app W).hom) hc
    constructor
    intro K _
    constructor
    intro D
    have hL : PreservesColimitsOfShape K
        (PresheafOfModules.sheafification.{v} (R := R.over Y) (𝟙 (R.over Y).obj)) :=
      (PresheafOfModules.sheafificationAdjunction (𝟙 (R.over Y).obj)).leftAdjoint_preservesColimits.1
    have hLP : PreservesColimitsOfShape K
        (PresheafOfModules.sheafification.{v} (R := R.over Y) (𝟙 (R.over Y).obj) ⋙
          SheafOfModules.pushforward.{v} (J := J.over Z) (K := J.over Y) (F := Over.map g)
            (S := R.over Z) (R := R.over Y) (𝟙 _)) := by
      have e := (TauCeti.SheafOfModules.pushforwardSheafificationNatIso
          (J := J.over Z) (K := J.over Y) (Over.map g) (R.over Y)).symm
      refine @preservesColimitsOfShape_of_natIso _ _ _ _ _ _ _ _ e ?_
      exact @Limits.comp_preservesColimitsOfShape _ _ _ _ _ _ _ _ _ _ hPSh.1
        (PresheafOfModules.sheafificationAdjunction _).leftAdjoint_preservesColimits.1
    have : PreservesColimit
        ((D ⋙ SheafOfModules.forget (R.over Y)) ⋙
          PresheafOfModules.sheafification.{v} (R := R.over Y) (𝟙 (R.over Y).obj))
        (SheafOfModules.pushforward.{v} (J := J.over Z) (K := J.over Y) (F := Over.map g)
          (S := R.over Z) (R := R.over Y) (𝟙 _)) :=
      preservesColimit_of_preserves_colimit_cocone
        (isColimitOfPreserves _ (colimit.isColimit (D ⋙ SheafOfModules.forget (R.over Y))))
        (isColimitOfPreserves
          (PresheafOfModules.sheafification.{v} (R := R.over Y) (𝟙 (R.over Y).obj) ⋙
            SheafOfModules.pushforward.{v} (J := J.over Z) (K := J.over Y) (F := Over.map g)
              (S := R.over Z) (R := R.over Y) (𝟙 _))
          (colimit.isColimit (D ⋙ SheafOfModules.forget (R.over Y))))
    let e : D ≅ (D ⋙ SheafOfModules.forget (R.over Y)) ⋙
        PresheafOfModules.sheafification.{v} (R := R.over Y) (𝟙 (R.over Y).obj) :=
      Functor.isoWhiskerLeft D
        (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 (R.over Y).obj)).counit).symm
    exact preservesColimit_of_iso_diagram _ e.symm
  have : PreservesColimitsOfSize.{v, v} (SheafOfModules.overMap.{v} R g) := by
    refine ⟨fun {K} _ => ?_⟩
    have : PreservesColimitsOfShape K
        (SheafOfModules.pushforward.{v} (J := J.over Z) (K := J.over Y) (F := Over.map g)
          (S := R.over Z) (R := R.over Y) (𝟙 _)) := hP.1
    exact preservesColimitsOfShape_of_natIso (SheafOfModules.pushforwardCongr hφ.symm)
  exact ⟨(P.map (SheafOfModules.overMap.{v} R g)
    (SheafOfModules.overMapUnitIso (R := R) g).symm).ofIsIso
      ((SheafOfModules.overFunctorMap.{v} R g).app M).hom⟩

end HodgeAtoms.Stack
