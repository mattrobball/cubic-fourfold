module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.two_cell_cube
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.two_cell_cube

/-!
# The equation of a commuting cube of 2-isomorphisms
-/

public section

open CategoryTheory
open scoped Bicategory

namespace HodgeAtoms.Stack

universe w v u

/-- A cube of 2-isomorphisms commutes exactly when its two composites are equal. -/
theorem twoCellCubeCommutes_iff {B : Type u} [Bicategory.{w, v} B] {W₁ D₁ W₂ D₂ A A' C C' : B}
    {δ₁ : W₁ ⟶ D₁} {δ₂ : W₂ ⟶ D₂} {m : W₂ ⟶ W₁} {n : D₂ ⟶ D₁} (ε : m ≫ δ₁ ≅ δ₂ ≫ n)
    {i : A ⟶ A'} {j : C ⟶ C'} {a : C ⟶ A} {b : C' ⟶ A'} (ew : a ≫ i ≅ j ≫ b)
    {t : A ⟶ W₁} {k₁ : A' ⟶ D₁} (σ₁ : t ≫ δ₁ ≅ i ≫ k₁)
    {s : C ⟶ W₂} {k₂ : C' ⟶ D₂} (σ₂ : s ≫ δ₂ ≅ j ≫ k₂)
    (Θ : s ≫ m ≅ a ≫ t) (β : k₂ ≫ n ≅ b ≫ k₁) :
    TwoCellCubeCommutes ε ew σ₁ σ₂ Θ β ↔
      Bicategory.whiskerRightIso Θ δ₁ ≪≫
          (Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso _ σ₁ ≪≫
            (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso ew _ ≪≫
            Bicategory.associator _ _ _) =
        (Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso _ ε ≪≫
            (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso σ₂ _ ≪≫
            Bicategory.associator _ _ _) ≪≫ Bicategory.whiskerLeftIso _ β :=
  Iff.rfl

end HodgeAtoms.Stack
