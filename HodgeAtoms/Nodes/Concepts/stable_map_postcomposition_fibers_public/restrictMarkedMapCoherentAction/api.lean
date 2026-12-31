module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.restrictMarkedMapCoherentAction
import all HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.restrictMarkedMapCoherentAction

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj

namespace HodgeAtoms

universe u r

section ActionConstructions

variable {S Y : Scheme.{u}} {sY : Y ⟶ S} {𝒢 : (Over S)ᵒᵖ ⥤ GrpCat.{r}}

/-- On objects, the map along a labelled arrow in the full subcategory of a closed property of
the marked-map action pseudofunctor applies the combined pullback-and-postcomposition functor. -/
theorem markedMapActionPseudofunctor_map_obj
    (A : TargetPresheafAction sY 𝒢) (n : ℕ)
    (P : (markedMapActionPseudofunctor A n).ObjectProperty) [P.IsClosedUnderMapObj]
    {a b : LocallyDiscrete (Grothendieck (𝒢 ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat))}
    (f : a ⟶ b) (X : ↑(P.fullsubcategory.obj a)) :
    ((P.fullsubcategory.map f).toFunctor.obj X).obj =
      (markedMapActPull A n f.as).obj X.obj := by
  cases f
  rfl

end ActionConstructions

end HodgeAtoms
