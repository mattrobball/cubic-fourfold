module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.square_iso
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.equality_iso_refl.api

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans Bicategory
namespace HodgeAtoms
universe u

/-- The square comparison is natural in the complex on the target. -/
theorem dmDerivedPullbackSquareIso_naturality
    {X Y Z W : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W)
    [HasDerivedCategory.{u + 1} (DifferentialStackModules X)]
    [HasDerivedCategory.{u + 1} (DifferentialStackModules Y)]
    [HasDerivedCategory.{u + 1} (DifferentialStackModules Z)]
    [HasDerivedCategory.{u + 1} (DifferentialStackModules W)]
    {d : StackInGroupoids.Hom W Y} {g : StackInGroupoids.Hom Y X}
    {e : StackInGroupoids.Hom W Z} {k : StackInGroupoids.Hom Z X}
    (h : d.vcomp g = e.vcomp k)
    {U V : DerivedCategory (DifferentialStackModules X)} (f : U ⟶ V) :
    (dmStackDerivedPullback d hY hW).map ((dmStackDerivedPullback g hX hY).map f) ≫
      (dmDerivedPullbackSquareIso hX hY hZ hW h V).hom =
    (dmDerivedPullbackSquareIso hX hY hZ hW h U).hom ≫
      (dmStackDerivedPullback e hZ hW).map ((dmStackDerivedPullback k hX hZ).map f) := by
  let a := dmDerivedPullbackCompIso g d hX hY hW
  let b := dmDerivedPullbackCompIso k e hX hZ hW
  apply (cancel_epi (a.hom.app U)).mp
  have ha := a.hom.naturality f
  have hb := b.hom.naturality f
  simp only [Functor.comp_map] at ha hb
  rw [← Category.assoc, ← ha, Category.assoc, dmDerivedPullbackSquareIso_hom,
    ← Category.assoc, dmStackDerivedPullbackEqualityAppIso_naturality,
    Category.assoc, hb, ← Category.assoc (a.hom.app U), dmDerivedPullbackSquareIso_hom,
    Category.assoc]

end HodgeAtoms
