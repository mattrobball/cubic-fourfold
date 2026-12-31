module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.derivedPullbackTopHomologyMap
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.derivedPullbackTopHomologyMap

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {J' : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J' AddCommGrpCat.{w}] [J'.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A : Sheaf J CommRingCat.{w}} {B : Sheaf J' CommRingCat.{w}}
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf A))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]

/-- Unfolding equation for `derivedPullbackTopHomologyMap`. -/
theorem derivedPullbackTopHomologyMap_def
    (f : Sheaf.RingedToposMorphism A B)
    (L : DerivedCategory (SheafOfModules.{w} (ringCatSheaf A))) (n : ℤ)
    (hL : L.IsLE n) (hF : ((ringedToposTotalLeftPullback A B f).obj L).IsLE n) :
    derivedPullbackTopHomologyMap f L n hL hF =
      let V := (DerivedCategory.homologyFunctor _ n).obj L
      let q := (homologyToSingleAddEquiv L n hL V).symm (𝟙 V)
      let F := ringedToposTotalLeftPullback A B f
      homologyToSingleAddEquiv (F.obj L) n hF ((modulePullback A B f).obj V)
        (F.map q ≫ ringedToposSinglePullbackComparison f n V) := by
  rfl

/-- Unfolding equation for `(derivedPullbackTopHomologyIso f L n hL).hom`. -/
theorem derivedPullbackTopHomologyIso_def
    (f : Sheaf.RingedToposMorphism A B)
    (L : DerivedCategory (SheafOfModules.{w} (ringCatSheaf A))) (n : ℤ)
    (hL : L.IsLE n) :
    (derivedPullbackTopHomologyIso f L n hL).hom =
      derivedPullbackTopHomologyMap f L n hL
        (derivedPullbackTopHomology_isIso f L n hL).choose := by
  rfl

end HodgeAtoms.Stack
