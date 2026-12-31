module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.CategoryTheory.Monoidal.MateAsInternalHomPre
import StacksFrontier.AlgebraicGeometry.Perfect.RelativeExtCanonical.MonoidalMates

public section
open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open Stacks.CategoryTheory.ExactPairing

namespace HodgeAtoms.Stack

/-- For dualizable objects, testing a map after tensor on maps out of the
unit is equivalent to testing its internal dual by precomposition. -/
theorem dualPrecompInjective {C : Type*} [Category* C] [MonoidalCategory C]
    [BraidedCategory C] [MonoidalClosed C] {X Y X' Y' : C}
    [ExactPairing X X'] [ExactPairing Y Y'] (f : X ⟶ Y) (N : C)
    (h : Function.Injective (fun a : 𝟙_ C ⟶ X ⊗ N => a ≫ f ▷ N)) :
    Function.Injective (fun a : (ihom X).obj (𝟙_ C) ⟶ N => (pre f).app (𝟙_ C) ≫ a) := by
  let qX : ExactPairing X ((ihom X).obj (𝟙_ C)) :=
    exactPairingCongrRight (Stacks.CategoryTheory.rightDualIsoIhomUnit X X').symm
  let qY : ExactPairing Y ((ihom Y).obj (𝟙_ C)) :=
    exactPairingCongrRight (Stacks.CategoryTheory.rightDualIsoIhomUnit Y Y').symm
  have e := mate_eq_pre_app qX qY (evaluation_exactPairingRightDualIhomUnit X X')
    (evaluation_exactPairingRightDualIhomUnit Y Y') f
  intro a b hab
  change (pre f).app (𝟙_ C) ≫ a = (pre f).app (𝟙_ C) ≫ b at hab
  rw [← e] at hab
  apply (cancel_epi (ρ_ ((ihom X).obj (𝟙_ C))).hom).mp
  apply (@tensorLeftHomEquiv C _ _ (𝟙_ C) X _ N qX).injective
  apply h
  dsimp only
  rw [← tensorLeftHomEquiv_mate_whiskerRight qX qY f,
    ← tensorLeftHomEquiv_mate_whiskerRight qX qY f,
    MonoidalCategory.rightUnitor_naturality_assoc,
    MonoidalCategory.rightUnitor_naturality_assoc, hab]

end HodgeAtoms.Stack
