module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.Ring.Adjunctions
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Sites.Sheaf

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

universe u v r w

/-- Universe-lift the values of a sheaf of commutative rings, on the same site. -/
@[blueprint "comm_ring_sheaf_universe_lift"]
def commRingSheafUniverseLift {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C} (R : Sheaf J CommRingCat.{r}) :
    Sheaf J CommRingCat.{max r w u v} := by
  let F : CommRingCat.{r} ⥤ CommRingCat.{max r w u v} :=
    { obj := fun A => CommRingCat.of (ULift.{max w u v} A)
      map := fun f => CommRingCat.ofHom
        (ULift.ringEquiv.symm.toRingHom.comp (f.hom.comp ULift.ringEquiv.toRingHom)) }
  refine ⟨R.obj ⋙ F, ?_⟩
  have : ReflectsLimitsOfSize.{v, max v u} (forget CommRingCat.{max r w u v}) :=
    reflectsLimits_of_reflectsIsomorphisms
  apply Presheaf.isSheaf_of_isSheaf_comp _ _ (forget CommRingCat.{max r w u v})
  rw [isSheaf_iff_isSheaf_of_type]
  change Presieve.IsSheaf J ((R.obj ⋙ forget CommRingCat.{r}) ⋙ uliftFunctor.{max w u v})
  apply Presieve.isSheaf_comp_uliftFunctor
  rw [← isSheaf_iff_isSheaf_of_type]
  have : PreservesLimitsOfSize.{v, max v u} (forget CommRingCat.{r}) :=
    CommRingCat.adj.rightAdjoint_preservesLimits
  exact Presheaf.isSheaf_comp_of_isSheaf _ _ (forget CommRingCat.{r}) R.property

end HodgeAtoms
