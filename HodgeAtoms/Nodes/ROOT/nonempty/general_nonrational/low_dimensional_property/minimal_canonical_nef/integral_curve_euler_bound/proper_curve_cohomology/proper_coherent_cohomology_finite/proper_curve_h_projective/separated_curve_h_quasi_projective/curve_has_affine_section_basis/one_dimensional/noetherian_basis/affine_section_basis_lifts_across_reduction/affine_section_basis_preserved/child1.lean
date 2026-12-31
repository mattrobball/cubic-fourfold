module

public meta import HodgeAtoms.Blueprint.Attr

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.affine_section_basis_lifts_across_reduction.affine_section_basis_preserved.child1.child1Child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.affine_section_basis_lifts_across_reduction.affine_section_basis_preserved.child1.child1Child2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.ample_section_basis_criterion
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality

@[expose] public section

open AlgebraicGeometry

universe u

/-- Stacks Project, Cohomology of Schemes, Lemma 30.17.5 (Tag 09MS): ampleness
is invariant under a closed immersion of Noetherian schemes that is a homeomorphism
on underlying spaces. The existing affine-section-basis criterion expresses
ampleness, and equality of line-bundle classes identifies the pullback with `M`. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.affine_section_basis_lifts_across_reduction.affine_section_basis_preserved.child1"]
theorem HodgeAtoms.affine_section_basis_invariant_under_homeomorphic_closed_immersion
    {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (hhomeo : IsHomeomorph i.base) [IsNoetherian Z] [IsNoetherian X]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (M : TauCeti.AlgebraicGeometry.InvertibleSheaf Z)
    (hclass : TauCeti.AlgebraicGeometry.LineBundleClass.pullback i
        (TauCeti.AlgebraicGeometry.LineBundleClass.mk L) =
      TauCeti.AlgebraicGeometry.LineBundleClass.mk M) :
    HodgeAtoms.HasAffineSectionBasis X L ↔
      HodgeAtoms.HasAffineSectionBasis Z M := by
  constructor
  · exact HodgeAtoms.affine_section_basis_transfer_to_closed_subscheme
      i hhomeo L M hclass
  · exact HodgeAtoms.affine_section_basis_transfer_from_closed_subscheme
      i hhomeo L M hclass

end
