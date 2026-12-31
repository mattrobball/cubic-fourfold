module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Coalgebra.Comodule.Preadditive
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Limits
public import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.Algebra.Category.ModuleCat.FilteredColimits

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open TauCeti (ComoduleCat)

namespace HodgeAtoms

variable {K H : Type} [Field K] [AddCommGroup H] [Module K H] [Coalgebra K H]
    {C : Type*} [Category C] {J : Type*} {E : J → Type*} [∀ j, Category (E j)]
    (F : ComoduleCat.{0,0,0} K H ⥤ C) (P : ∀ j, C ⥤ E j)
    (hP : JointlyReflectIsomorphisms P)
    (G : ∀ j, ModuleCat.{0} K ⥤ E j)
    (e : ∀ j, F ⋙ P j ≅ forget₂ (ComoduleCat.{0,0,0} K H) (ModuleCat.{0} K) ⋙ G j)

include hP e

set_option backward.isDefEq.respectTransparency false in
/-- A functor from comodules locally identified with scalar extension along a jointly conservative family carries directed unions to colimits if restriction and local scalar extension preserve the relevant colimits. -/
theorem comoduleUnionOfLocalTrivializations
    {I : Type 1} [SmallCategory I] [IsFiltered I] {D : I ⥤ ComoduleCat.{0,0,0} K H}
    [HasColimit (D ⋙ F)] [∀ j, PreservesColimit (D ⋙ F) (P j)]
    [∀ j, PreservesColimit (D ⋙ forget₂ _ (ModuleCat.{0} K)) (G j)]
    (c : Cocone D) (hi : ∀ i, Function.Injective (c.ι.app i))
    (hs : ∀ x : c.pt, ∃ (i : I) (y : D.obj i), c.ι.app i y = x) :
    Nonempty (IsColimit (F.mapCocone c)) := by
  let U := forget₂ (ComoduleCat.{0,0,0} K H) (ModuleCat.{0} K)
  have hc : Nonempty (IsColimit (U.mapCocone c)) := by
    refine ⟨TauCeti.ModuleCat.isColimitOfJointlySurjective _ hs ?_⟩
    intro i j x y h
    obtain ⟨k,f,g,-⟩ := IsFilteredOrEmpty.cocone_objs i j
    refine ⟨k,f,g,hi k ?_⟩
    change c.ι.app k (D.map f x) = c.ι.app k (D.map g y)
    rw [← ComoduleCat.comp_apply K H, ← ComoduleCat.comp_apply K H, c.w f, c.w g]
    exact h
  obtain ⟨hc⟩ := hc
  refine ⟨hP.jointlyReflectsColimit (c := F.mapCocone c) ?_⟩
  intro j
  exact IsColimit.mapCoconeEquiv (e j).symm (c := c) (isColimitOfPreserves (G j) hc)

end HodgeAtoms
