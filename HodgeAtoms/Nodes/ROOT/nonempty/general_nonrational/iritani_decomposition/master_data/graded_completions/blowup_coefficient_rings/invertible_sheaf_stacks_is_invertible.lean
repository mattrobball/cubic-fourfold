module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorInvertible
public import StacksFrontier.AlgebraicGeometry.PicardGroup.Scheme
import StacksFrontier.AlgebraicGeometry.InvertibleTrivialization.Sheaf
import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.GlobalTypesComparison

public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.BlowupCoefficientRings

/-- The underlying module of a TauCeti invertible sheaf on a scheme is invertible in the
Stacks sense: TauCeti invertibility is local freeness of rank one, which is Stacks tag 01C6(3)
with rank one, hence invertible by
`Stacks.SheafOfModules.Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one`. -/
@[blueprint "invertible_sheaf_stacks_is_invertible"]
theorem invertibleSheafStacksIsInvertible.{u} {Z : Scheme.{u}} (M : InvertibleSheaf Z) :
    Stacks.SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.property M.obj := by
  obtain ⟨q, hq⟩ := M.property.exists_isInvertible
  apply (Stacks.SheafOfModules.Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one
    Z M.obj).mpr
  refine ⟨q, hq.isLocallyFreeData, fun i => ⟨?_⟩⟩
  haveI : Subsingleton (q.generators i).I := hq.basisSubsingleton i
  exact { toFun := fun _ => 0
          invFun := fun _ => (hq.basisNonempty i).some
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => Subsingleton.elim _ _ }

end HodgeAtoms.BlowupCoefficientRings
