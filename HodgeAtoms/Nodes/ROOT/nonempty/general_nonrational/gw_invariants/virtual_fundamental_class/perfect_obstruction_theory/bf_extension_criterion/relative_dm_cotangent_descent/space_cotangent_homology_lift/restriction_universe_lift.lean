module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.Cotangent.SheavesOfRings.CotangentComplexULift
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.UniverseLiftFunctor
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposModuleRestriction
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ULiftFiniteColimits

/-! # The universe lift of sheaves of modules: restriction and exactness -/

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits Stacks.Sheaves.ToposPullback

universe u

/-- The sectionwise universe lift of sheaves of modules commutes with restriction along a continuous
functor of sites. -/
theorem nonempty_restriction_liftModule_iso {C : Type u} [Category.{u} C]
    (J : GrothendieckTopology C) (X : Stacks.AlgebraicGeometry.RingedSite.{u + 1, u, u})
    (G : C ⥤ X.C) [G.IsContinuous J X.J]
    (N : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf X.O)) :
    Nonempty ((restrictionModules J X.J G
        (Stacks.SheafOfModules.Tensor.ringSheaf
          (Stacks.SheafOfModules.CoherentLift.liftRingedSite X).O)).obj
        ((Stacks.SheafOfModules.CoherentLift.liftModuleFunctor X).obj N) ≅
      (Stacks.CategoryTheory.Sheaf.liftTargetModules.{u, u, u, u + 1} J
        ((G.sheafPushforwardContinuous CommRingCat.{u} J X.J).obj X.O)).obj
        ((restrictionModules J X.J G (Stacks.SheafOfModules.Tensor.ringSheaf X.O)).obj N)) :=
  ⟨Iso.refl _⟩

/-- Raising the universe of the sections of a sheaf of modules preserves finite limits. -/
private theorem moduleULift_preservesFiniteLimits {C : Type u} [Category.{u} C]
    (J : GrothendieckTopology C) (R : Sheaf J RingCat.{u})
    [HasSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}] :
    PreservesFiniteLimits (Stacks.SheafOfModules.moduleULift.{u + 1, u} R) := by
  let F := AddCommGrpCat.uliftFunctor.{u + 1, u}
  have h₁ : PreservesFiniteLimits (sheafCompose J F ⋙ sheafToPresheaf J AddCommGrpCat.{u + 1}) :=
    inferInstanceAs (PreservesFiniteLimits
      (sheafToPresheaf J AddCommGrpCat.{u} ⋙ (Functor.whiskeringRight _ _ _).obj F))
  have h₂ : PreservesFiniteLimits (sheafCompose J F) :=
    preservesFiniteLimits_of_reflects_of_preserves _ (sheafToPresheaf J AddCommGrpCat.{u + 1})
  have h₃ : PreservesFiniteLimits
      (Stacks.SheafOfModules.moduleULift.{u + 1, u} R ⋙ SheafOfModules.toSheaf.{u + 1} R) :=
    inferInstanceAs (PreservesFiniteLimits (SheafOfModules.toSheaf.{u} R ⋙ sheafCompose J F))
  have h₄ : ReflectsFiniteLimits (SheafOfModules.toSheaf.{u + 1} R) :=
    { reflects := fun _ => ⟨fun {_} => reflectsLimit_of_reflectsIsomorphisms _ _⟩ }
  exact preservesFiniteLimits_of_reflects_of_preserves _ (SheafOfModules.toSheaf.{u + 1} R)

/-- The sectionwise universe lift of sheaves of modules is exact. -/
theorem liftTargetModules_preservesHomology {C : Type u} [Category.{u} C]
    (J : GrothendieckTopology C) (B : Sheaf J CommRingCat.{u}) :
    (Stacks.CategoryTheory.Sheaf.liftTargetModules.{u, u, u, u + 1} J B).PreservesHomology := by
  have := Stacks.CategoryTheory.Sheaf.hasSheafifyAddCommGrpCat.{u, u, u} J
  have := Stacks.CategoryTheory.Sheaf.wEqualsLocallyBijectiveAddCommGrpCat.{u, u, u} J
  have := Stacks.CategoryTheory.Sheaf.hasSheafifyAddCommGrpCat.{u, u, u + 1} J
  have := Stacks.CategoryTheory.Sheaf.wEqualsLocallyBijectiveAddCommGrpCat.{u, u, u + 1} J
  let R := Stacks.SheafOfModules.Tensor.ringSheaf B
  let R' := Stacks.SheafOfModules.Tensor.ringSheaf
    ((sheafCompose J Stacks.AlgebraicGeometry.SheafOfModules.commRingCatULift.{u, u + 1}).obj B)
  let E := (Stacks.UniverseLift.uliftRingTransport.{u + 1} B.obj).sheafEquivalence (R := R) (R' := R')
  have h₁ : PreservesFiniteColimits (Stacks.SheafOfModules.moduleULift.{u + 1, u} R) :=
    Stacks.SheafOfModules.preservesFiniteColimits_moduleULift.{u + 1, u} R
  have h₂ : PreservesFiniteLimits (Stacks.SheafOfModules.moduleULift.{u + 1, u} R) :=
    moduleULift_preservesFiniteLimits J R
  have h₃ : PreservesFiniteColimits ((Stacks.UniverseLift.uliftRingTransport.{u + 1}
      B.obj).sheafFunctor (R := R) (R' := R')) :=
    inferInstanceAs (PreservesFiniteColimits E.functor)
  have h₄ : PreservesFiniteLimits ((Stacks.UniverseLift.uliftRingTransport.{u + 1}
      B.obj).sheafFunctor (R := R) (R' := R')) :=
    inferInstanceAs (PreservesFiniteLimits E.functor)
  have h₅ : PreservesFiniteColimits
      (Stacks.CategoryTheory.Sheaf.liftTargetModules.{u, u, u, u + 1} J B) :=
    comp_preservesFiniteColimits _ _
  have h₆ : PreservesFiniteLimits
      (Stacks.CategoryTheory.Sheaf.liftTargetModules.{u, u, u, u + 1} J B) :=
    comp_preservesFiniteLimits _ _
  infer_instance

end HodgeAtoms.Stack
