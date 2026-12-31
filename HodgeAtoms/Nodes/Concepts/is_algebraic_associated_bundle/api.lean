module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
import all HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory

namespace HodgeAtoms

universe u

/-- Unfolding characterization of `IsAlgebraicAssociatedBundle`. -/
theorem isAlgebraicAssociatedBundle_iff {S : Scheme.{u}} {G U X B : Over S}
    (actU : G ⊗ U ⟶ U) (actX : G ⊗ X ⟶ X) (π : U ⟶ B) (Y : Over B.left)
    (cover : U ⊗ X ⟶ (Over.map B.hom).obj Y) :
    IsAlgebraicAssociatedBundle actU actX π Y cover ↔
      IsPullback cover (fst U X) (Over.homMk Y.hom rfl : (Over.map B.hom).obj Y ⟶ B) π ∧
        lift (G ◁ fst U X ≫ actU) (G ◁ snd U X ≫ actX) ≫ cover = snd G (U ⊗ X) ≫ cover := by
  rfl

end HodgeAtoms
