module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.id_section
public section
open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

theorem coneSpecialization_transportIso {C : Type*} [Category* C] {ι : Type*}
    (F : ι → C) (Y : C) (P : ∀ i, (F i ≅ Y) → Prop)
    {i j : ι} (h : i = j) (e : F j ≅ Y) (he : P j e) :
    P i (eqToIso (congrArg F h) ≪≫ e) := by
  subst i
  simpa using he

attribute [-instance] instHasWeakSheafifyAddCommGrpCat_hodgeAtoms
attribute [local instance high] CategoryTheory.Limits.hasFiniteLimits_of_hasCountableLimits
theorem coneSpecialization_idSection {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (f : StackInGroupoids.Hom X X) {f₀ : StackInGroupoids.Hom X X} (hf : f = f₀)
    (a : Sheaf.RingedToposMorphism.Iso (inducedEtaleRingedToposMorphism f₀ hX hX)
      (Sheaf.RingedToposMorphism.id (structureSheafCommRing X.toSchPseudofunctor)))
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    let R := structureSheafCommRing X.toSchPseudofunctor
    let F := fun g : StackInGroupoids.Hom X X => Sheaf.modulePullback.{1} R R
      (inducedEtaleRingedToposMorphism g hX hX)
    let e := eqToIso (congrArg F hf) ≪≫ Sheaf.modulePullbackTwoIso.{1} a ≪≫
      Sheaf.modulePullbackIdIso R
    ∃ v : (sectionPairPresheaf f U hX hX).obj (op U),
      ∀ (M : SheafOfModules.{1} (ringCatSheaf R)) (x : M.val.obj (op U)),
        (e.inv.app M).val.app (op U) x = etaleSectionPullbackPub f hX hX M U U v x := by
  intro R F e
  let P := fun (g : StackInGroupoids.Hom X X) (k : F g ≅ 𝟭 _) =>
    ∃ v : (sectionPairPresheaf g U hX hX).obj (op U),
      ∀ (M : SheafOfModules.{1} (ringCatSheaf R)) (x : M.val.obj (op U)),
        (k.inv.app M).val.app (op U) x = etaleSectionPullbackPub g hX hX M U U v x
  exact coneSpecialization_transportIso F (𝟭 _) P hf
    (Sheaf.modulePullbackTwoIso.{1} a ≪≫ Sheaf.modulePullbackIdIso R)
    (coneSpecialization_idPointPair hX f₀ U a)
end HodgeAtoms.Stack
