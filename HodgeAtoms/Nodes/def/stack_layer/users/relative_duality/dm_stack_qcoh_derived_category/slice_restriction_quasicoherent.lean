module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Category.Ring.FilteredColimits
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction

@[expose] public noncomputable section

open CategoryTheory Limits

namespace HodgeAtoms.Stack

universe v

/-- On any small site, the restriction of a quasi-coherent sheaf of modules to the slice over an
object is quasi-coherent. Unlike Mathlib's `SheafOfModules.isQuasicoherent_over`, this does not
assume that the site has pullbacks or binary products. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.slice_restriction_quasicoherent"]
theorem sliceRestriction_isQuasicoherent {C : Type v} [SmallCategory C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{v}}
    (M : SheafOfModules.{v} R) (hM : M.IsQuasicoherent) (U : C) :
    (M.over U).IsQuasicoherent := by
  have : M.IsQuasicoherent := hM
  apply SheafOfModules.isQuasicoherent_pushforward (Over.forget U) (𝟙 (R.over U)) (Iso.refl _)
  intro X Y f
  let G' : Over X ⥤ Over Y := Over.post (X := X) (Over.forget U) ⋙ Over.map f
  have : G'.IsContinuous ((J.over U).over X) (J.over Y) :=
    Functor.isContinuous_comp _ _ _ (J.over _) _
  have : G'.IsCocontinuous ((J.over U).over X) (J.over Y) :=
    isCocontinuous_comp _ _ _ (J.over _)
  let φ : ((R.over U).over X) ⟶
      (G'.sheafPushforwardContinuous RingCat.{v} ((J.over U).over X) (J.over Y)).obj (R.over Y) :=
    ((Over.forget X).sheafPushforwardContinuous RingCat.{v} ((J.over U).over X) (J.over U)).map
      (𝟙 (R.over U))
  have hφ : φ = 𝟙 _ := by
    ext1
    rfl
  suffices hP : PreservesColimitsOfSize.{v, v}
      (SheafOfModules.pushforward.{v} (J := (J.over U).over X) (K := J.over Y) (F := G')
        (R := R.over Y) (𝟙 _)) by
    refine ⟨fun {K} _ ↦ ?_⟩
    have : PreservesColimitsOfShape K
        (SheafOfModules.pushforward.{v} (J := (J.over U).over X) (K := J.over Y) (F := G')
          (S := (R.over U).over X) (R := R.over Y) (𝟙 _)) := hP.1
    exact preservesColimitsOfShape_of_natIso (SheafOfModules.pushforwardCongr hφ.symm)
  have hPSh : PreservesColimitsOfSize.{v, v}
      (PresheafOfModules.pushforward.{v} (F := G')
        (TauCeti.SheafOfModules.pushforwardRingIso
          (J := (J.over U).over X) (K := J.over Y) G' (R.over Y)).inv) := by
    constructor
    intro K _
    constructor
    intro D
    refine ⟨fun {c} hc ↦ ⟨PresheafOfModules.evaluationJointlyReflectsColimits _ _ fun W ↦ ?_⟩⟩
    exact isColimitOfPreserves
      (PresheafOfModules.evaluation (R.over Y).obj (G'.op.obj W) ⋙
        ModuleCat.restrictScalars
          ((TauCeti.SheafOfModules.pushforwardRingIso
            (J := (J.over U).over X) (K := J.over Y) G' (R.over Y)).inv.app W).hom) hc
  constructor
  intro K _
  constructor
  intro D
  have hL : PreservesColimitsOfShape K
      (PresheafOfModules.sheafification.{v} (R := R.over Y) (𝟙 (R.over Y).obj)) :=
    (PresheafOfModules.sheafificationAdjunction (𝟙 (R.over Y).obj)).leftAdjoint_preservesColimits.1
  have hLP : PreservesColimitsOfShape K
      (PresheafOfModules.sheafification.{v} (R := R.over Y) (𝟙 (R.over Y).obj) ⋙
        SheafOfModules.pushforward.{v} (J := (J.over U).over X) (K := J.over Y) (F := G')
          (R := R.over Y) (𝟙 _)) :=
    preservesColimitsOfShape_of_natIso
      (TauCeti.SheafOfModules.pushforwardSheafificationNatIso
        (J := (J.over U).over X) (K := J.over Y) G' (R.over Y)).symm
  have : PreservesColimit
      ((D ⋙ SheafOfModules.forget (R.over Y)) ⋙
        PresheafOfModules.sheafification.{v} (R := R.over Y) (𝟙 (R.over Y).obj))
      (SheafOfModules.pushforward.{v} (J := (J.over U).over X) (K := J.over Y) (F := G')
        (R := R.over Y) (𝟙 _)) :=
    preservesColimit_of_preserves_colimit_cocone
      (isColimitOfPreserves _ (colimit.isColimit (D ⋙ SheafOfModules.forget (R.over Y))))
      (isColimitOfPreserves
        (PresheafOfModules.sheafification.{v} (R := R.over Y) (𝟙 (R.over Y).obj) ⋙
          SheafOfModules.pushforward.{v} (J := (J.over U).over X) (K := J.over Y) (F := G')
            (R := R.over Y) (𝟙 _))
        (colimit.isColimit (D ⋙ SheafOfModules.forget (R.over Y))))
  let e : D ≅ (D ⋙ SheafOfModules.forget (R.over Y)) ⋙
      PresheafOfModules.sheafification.{v} (R := R.over Y) (𝟙 (R.over Y).obj) :=
    Functor.isoWhiskerLeft D
      (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 (R.over Y).obj)).counit).symm
  exact preservesColimit_of_iso_diagram _ e.symm

end HodgeAtoms.Stack
