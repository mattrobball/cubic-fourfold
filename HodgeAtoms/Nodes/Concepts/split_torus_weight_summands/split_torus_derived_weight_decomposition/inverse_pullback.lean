module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent

/-!
# Derived pull-back along a morphism with a strict inverse
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

/-- Derived pull-back along a morphism with a strict two-sided inverse is an equivalence of
categories, for any choice of the derived categories. -/
theorem dmStackDerivedPullback_isEquivalence_of_inverse {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom X Y)
    (h1 : Pseudofunctor.StrongTrans.vcomp f g =
      Pseudofunctor.StrongTrans.id Y.toSchPseudofunctor)
    (h2 : Pseudofunctor.StrongTrans.vcomp g f =
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    [HasDerivedCategory.{u + 1} (DifferentialStackModules X)]
    [HasDerivedCategory.{u + 1} (DifferentialStackModules Y)] :
    (dmStackDerivedPullback f hX hY).IsEquivalence :=
  (CategoryTheory.Equivalence.mk _ (dmStackDerivedPullback g hY hX)
    ((dmDerivedPullbackIdentityIso _ hX).symm ≪≫
      eqToIso (congrArg (fun k => dmStackDerivedPullback k hX hX) h2.symm) ≪≫
      dmDerivedPullbackCompIso f g hX hY hX)
    ((dmDerivedPullbackCompIso g f hY hX hY).symm ≪≫
      eqToIso (congrArg (fun k => dmStackDerivedPullback k hY hY) h1) ≪≫
      dmDerivedPullbackIdentityIso _ hY)).isEquivalence_functor

/-- Pulling back along `f` and then along `g` is pulling back along any morphism equal to their
composite. -/
theorem nonempty_dmStackDerivedPullback_comp_iso {X Y Z : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom Z Y) (k : StackInGroupoids.Hom Z X)
    (h : Pseudofunctor.StrongTrans.vcomp g f = k)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    [HasDerivedCategory.{u + 1} (DifferentialStackModules X)]
    [HasDerivedCategory.{u + 1} (DifferentialStackModules Y)]
    [HasDerivedCategory.{u + 1} (DifferentialStackModules Z)] :
    Nonempty (dmStackDerivedPullback f hX hY ⋙ dmStackDerivedPullback g hY hZ ≅
      dmStackDerivedPullback k hX hZ) := by
  subst h
  exact ⟨(dmDerivedPullbackCompIso f g hX hY hZ).symm⟩

end HodgeAtoms
