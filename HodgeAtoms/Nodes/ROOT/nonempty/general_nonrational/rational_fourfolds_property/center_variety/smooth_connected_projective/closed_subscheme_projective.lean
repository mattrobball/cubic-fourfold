module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace

public section

open CategoryTheory

universe u

namespace HodgeAtoms

/-- Let `k` be a field, `V` a projective `k`-scheme with structure morphism `p : V ⟶ Spec k`, and
`i : W ⟶ V` a closed immersion. Then the composite `W ⟶ V ⟶ Spec k` is projective: composing a
closed immersion `V ⟶ ℙ^d_k` over `k` with `i` gives a closed immersion `W ⟶ ℙ^d_k` over `k`. -/
@[blueprint "ROOT.nonempty.general_nonrational.rational_fourfolds_property.center_variety.smooth_connected_projective.closed_subscheme_projective"]
theorem closedSubscheme_isProjective (k : Type u) [Field k] {V W : AlgebraicGeometry.Scheme.{u}}
    (p : V ⟶ AlgebraicGeometry.Spec (CommRingCat.of k)) [AlgebraicGeometry.IsProjective p]
    (i : W ⟶ V) [AlgebraicGeometry.IsClosedImmersion i] :
    AlgebraicGeometry.IsProjective (i ≫ p) := by
  obtain ⟨P⟩ := ‹AlgebraicGeometry.IsProjective p›.nonempty_presentation
  exact ⟨⟨
    { ambientDimension := P.ambientDimension
      immersion := i ≫ P.immersion
      isClosedImmersion := by
        let := P.isClosedImmersion
        infer_instance
      immersion_toBase := by rw [Category.assoc, P.immersion_toBase] }⟩⟩

end HodgeAtoms
