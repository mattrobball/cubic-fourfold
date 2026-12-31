module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.NatIso
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportOpenRestrictionBijective
import StacksFrontier.Algebra.Homology.DerivedCategory.SingleDegreeHom

public section
open CategoryTheory
namespace HodgeAtoms.Stack

/-- Bijectivity on a pair of hom sets can be checked before or after
changing presentations by functors bijective on the relevant hom sets. -/
theorem bijective_of_comparison_square
    {C D A B : Type*} [Category C] [Category D] [Category A] [Category B]
    (r : C ⥤ D) (R : A ⥤ B) (j : C ⥤ A) (k : D ⥤ B)
    (e : j ⋙ R ≅ r ⋙ k) (x y : C) {a b : A}
    (u : j.obj x ≅ a) (v : j.obj y ≅ b)
    (hj : Function.Bijective (fun g : x ⟶ y => j.map g))
    (hk : Function.Bijective (fun g : r.obj x ⟶ r.obj y => k.map g)) :
    Function.Bijective (fun g : x ⟶ y => r.map g) ↔
      Function.Bijective (fun g : a ⟶ b => R.map g) := by
  have hj' := Function.Bijective.of_comp_iff (fun g : j.obj x ⟶ j.obj y => R.map g) hj
  have hk' := Function.Bijective.of_comp_iff' hk (fun g : x ⟶ y => r.map g)
  constructor
  · intro h
    apply Stacks.DerivedCategory.bijective_map_of_iso R u.symm v.symm
    exact hj'.mp (Stacks.EtaleCohomology.bijective_map_of_natIso e (hk'.mpr h))
  · intro h
    exact hk'.mp (Stacks.EtaleCohomology.bijective_map_of_natIso e.symm
      (hj'.mpr (Stacks.DerivedCategory.bijective_map_of_iso R u v h)))

end HodgeAtoms.Stack
