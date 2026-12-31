module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory

namespace HodgeAtoms

universe u

/-- `Y → B` with the orbit map `cover : U × X → Y` is the associated bundle `U ×ᴳ X`:
the square over `π : U → B` is cartesian and `cover` is invariant under the diagonal action. -/
@[blueprint "is_algebraic_associated_bundle"]
def IsAlgebraicAssociatedBundle {S : Scheme.{u}} {G U X B : Over S}
    (actU : G ⊗ U ⟶ U) (actX : G ⊗ X ⟶ X) (π : U ⟶ B) (Y : Over B.left)
    (cover : U ⊗ X ⟶ (Over.map B.hom).obj Y) : Prop :=
  IsPullback cover (fst U X) (Over.homMk Y.hom rfl : (Over.map B.hom).obj Y ⟶ B) π ∧
    lift (G ◁ fst U X ≫ actU) (G ◁ snd U X ≫ actX) ≫ cover = snd G (U ⊗ X) ≫ cover

end HodgeAtoms
