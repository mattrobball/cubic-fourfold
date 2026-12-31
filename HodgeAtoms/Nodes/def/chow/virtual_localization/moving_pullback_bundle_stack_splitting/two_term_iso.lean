module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.Homology.DoubleMappingCone
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.two_term_double

public section

open CategoryTheory Limits
open scoped HomologicalComplex

namespace HodgeAtoms

/-- A cochain complex concentrated in degrees `-1` and `0` with the given two term
isomorphisms and compatible differential is isomorphic to the two-term complex on the
transported differential. -/
theorem nonempty_iso_double_of_supported {C : Type*} [Category* C]
    [HasZeroMorphisms C] [HasZeroObject C]
    (K : HomologicalComplex C (ComplexShape.up ℤ))
    (hsupport : ∀ j : ℤ, j ≠ -1 → j ≠ 0 → Limits.IsZero (K.X j))
    {X₀ X₁ : C} (d : X₀ ⟶ X₁)
    (e₀ : X₀ ≅ K.X (-1)) (e₁ : X₁ ≅ K.X 0)
    (hcomm : e₀.hom ≫ K.d (-1) 0 = d ≫ e₁.hom) :
    Nonempty (HomologicalComplex.double d
      (by decide : (ComplexShape.up ℤ).Rel (-1) 0) ≅ K) := by
  have hout : ∀ j : ℤ, (ComplexShape.up ℤ).Rel 0 j → e₁.hom ≫ K.d 0 j = 0 := by
    intro j hj
    change (0 : ℤ) + 1 = j at hj
    have hz : K.d 0 j = 0 := (hsupport j (by omega) (by omega)).eq_of_tgt _ _
    rw [hz, Limits.comp_zero]
  exact ⟨Stacks.HomologicalComplex.doubleIsoOfIsZero d
    (by decide : (ComplexShape.up ℤ).Rel (-1) 0) (by decide) K e₀ e₁ hcomm hout hsupport⟩

end HodgeAtoms
