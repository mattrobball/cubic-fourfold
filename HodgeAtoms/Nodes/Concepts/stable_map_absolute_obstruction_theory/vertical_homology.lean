module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.Triangulated

public section
open CategoryTheory Pretriangulated Limits
universe u v
namespace HodgeAtoms.Stack

/-- The integrated coefficient map is invertible on degree minus one
homology. The base bundle has no negative homology and the connecting
map vanishes on degree minus one by chartwise splitting. -/
theorem verticalBundleHomologyIso
    {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C]
    {V : C} {E D : DerivedCategory C}
    {a : (DerivedCategory.singleFunctor C 0).obj V ⟶ E}
    {f : E ⟶ D} {w : D ⟶ ((DerivedCategory.singleFunctor C 0).obj V)⟦(1 : ℤ)⟧}
    (ht : Triangle.mk a f w ∈ distTriang _)
    (hw : (DerivedCategory.homologyFunctor C (-1)).map w = 0) :
    IsIso ((DerivedCategory.homologyFunctor C (-1)).map f) := by
  have hz := DerivedCategory.isZero_of_isGE
    ((DerivedCategory.singleFunctor C 0).obj V) 0 (-1) (by decide)
  have : Mono ((DerivedCategory.homologyFunctor C (-1)).map f) :=
    (DerivedCategory.HomologySequence.exact₂ _ ht (-1)).mono_g_iff.mpr (hz.eq_of_src _ _)
  have : Epi ((DerivedCategory.homologyFunctor C (-1)).map f) :=
    (DerivedCategory.HomologySequence.exact₂ _ (rot_of_distTriang _ ht) (-1)).epi_f_iff.mpr hw
  exact isIso_of_mono_of_epi _

end HodgeAtoms.Stack
