module

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
import all HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso

public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- On each test scheme the composition comparison leaves sections unchanged. -/
theorem stackFiniteLocallyFree_pullbackCompIso_hom_app {W Z Y : StackInGroupoids.{u}}
    (f : W ⟶ Z) (g : Z ⟶ Y) (F : StackFiniteLocallyFreeModule Y)
    (w : W.toSchPseudofunctor.CoGrothendieckᵒᵖ) :
    (stackFiniteLocallyFree_pullbackCompIso f g F).hom.val.app w = 𝟙 _ := by
  rfl

end HodgeAtoms.Stack
