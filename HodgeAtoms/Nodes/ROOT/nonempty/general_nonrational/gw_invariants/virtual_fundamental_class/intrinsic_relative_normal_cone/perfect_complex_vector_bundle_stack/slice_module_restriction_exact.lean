module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExtensionByZero
import TauCeti.CategoryTheory.Sites.Continuous

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

universe u v

/-- Restriction to a slice and restriction along a map of slices are exact for
module sheaves. -/
@[blueprint "slice_module_restriction_exact"]
theorem sliceModuleRestriction_exact
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    (O : Sheaf J RingCat.{u}) (U : C) :
    (PreservesFiniteLimits (SheafOfModules.overFunctor.{u} O U) ∧
      PreservesFiniteColimits (SheafOfModules.overFunctor.{u} O U)) ∧
    ∀ {V : C} (g : V ⟶ U),
      PreservesFiniteLimits (SheafOfModules.overMap.{u} O g) ∧
        PreservesFiniteColimits (SheafOfModules.overMap.{u} O g) := by
  have hpush :
      ∀ {D₁ D₂ : Type u} [SmallCategory D₁] [SmallCategory D₂]
        {J₁ : GrothendieckTopology D₁} {J₂ : GrothendieckTopology D₂}
        (F : D₁ ⥤ D₂) [F.IsContinuous J₁ J₂] [F.IsCocontinuous J₁ J₂]
        (S : Sheaf J₁ RingCat.{u}) (R : Sheaf J₂ RingCat.{u})
        (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J₁ J₂).obj R),
        PreservesFiniteLimits (SheafOfModules.pushforward.{u} φ) ∧
          PreservesFiniteColimits (SheafOfModules.pushforward.{u} φ) := by
    intro D₁ D₂ _ _ J₁ J₂ F _ _ S R φ
    let e : SheafOfModules.pushforward.{u} φ ⋙ SheafOfModules.toSheaf.{u} S ≅
        SheafOfModules.toSheaf.{u} R ⋙
          F.sheafPushforwardContinuous AddCommGrpCat.{u} J₁ J₂ :=
      NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by cat_disch)
    have : PreservesFiniteLimits
        (SheafOfModules.pushforward.{u} φ ⋙ SheafOfModules.toSheaf.{u} S) :=
      preservesFiniteLimits_of_natIso e.symm
    have hlim : PreservesFiniteLimits (SheafOfModules.pushforward.{u} φ) :=
      preservesFiniteLimits_of_reflects_of_preserves _ (SheafOfModules.toSheaf.{u} S)
    have : (F.sheafPushforwardContinuous AddCommGrpCat.{u} J₁ J₂).IsLeftAdjoint :=
      (F.sheafAdjunctionCocontinuous AddCommGrpCat.{u} J₁ J₂).isLeftAdjoint
    have : PreservesFiniteColimits
        (SheafOfModules.pushforward.{u} φ ⋙ SheafOfModules.toSheaf.{u} S) :=
      preservesFiniteColimits_of_natIso e.symm
    have : ReflectsFiniteColimits (SheafOfModules.toSheaf.{u} S) :=
      Limits.reflectsFiniteColimits_of_reflectsIsomorphisms (SheafOfModules.toSheaf.{u} S)
    have hcolim : PreservesFiniteColimits (SheafOfModules.pushforward.{u} φ) :=
      preservesFiniteColimits_of_reflects_of_preserves _ (SheafOfModules.toSheaf.{u} S)
    exact ⟨hlim, hcolim⟩
  refine ⟨?_, fun {V} g => ?_⟩
  · exact hpush (Over.forget U) (O.over U) O (𝟙 (O.over U))
  · exact hpush (Over.map g) (O.over V) (O.over U) (Sheaf.pushforwardOverMapIso O g).inv

end HodgeAtoms.Stack
