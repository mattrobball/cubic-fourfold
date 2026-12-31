module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.LeftInvariantModel
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap

/-!
# Morphisms on a product are determined on a dense open part
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory

universe u

namespace HodgeAtoms

/-- Over an algebraically closed field, two morphisms from a product `G × B` of integral schemes to
a separated scheme are equal if they agree on `G × A` for a nonempty open subscheme `A` of `B`. -/
theorem over_hom_ext_of_whiskerLeft {k : Type u} [Field k] [IsAlgClosed k]
    {G A B X : Over (Spec (CommRingCat.of k))} (b : A ⟶ B) [IsOpenImmersion b.left]
    [Nonempty A.left] [IsIntegral G.left] [IsIntegral B.left] [X.left.IsSeparated]
    {f g : G ⊗ B ⟶ X} (h : (G ◁ b) ≫ f = (G ◁ b) ≫ g) : f = g := by
  have hA : IsIntegral A.left := isIntegral_of_isOpenImmersion b.left
  have h1 : IsIntegral (G ⊗ A).left :=
    Stacks.AlgebraicGeometry.GenericQuotientFlat.isIntegral_tensor_left G A
  have h2 : IsIntegral (G ⊗ B).left :=
    Stacks.AlgebraicGeometry.GenericQuotientFlat.isIntegral_tensor_left G B
  have h3 : IsOpenImmersion (G ◁ b).left := by
    rw [Over.whiskerLeft_left]
    infer_instance
  have h4 : IsDominant (G ◁ b).left :=
    ⟨(G ◁ b).left.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  apply Over.OverMorphism.ext
  exact ext_of_isDominant (G ◁ b).left (congrArg (fun k => k.left) h)

end HodgeAtoms
