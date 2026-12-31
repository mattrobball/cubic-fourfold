module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.affine_section_basis_lifts_across_reduction.picard_class_surjective.square_zero_units_H1_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.affine_section_basis_lifts_across_reduction.picard_class_surjective.invertible_lift_of_H1_surjective

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.affine_section_basis_lifts_across_reduction.picard_class_surjective.square_zero_dim_one_picard_lifting"]
theorem square_zero_dim_one_picard_lifting
    {X Z : Scheme.{u}} [IsNoetherian X] [IsNoetherian Z]
    (i : Z ⟶ X) (hi : IsClosedImmersion i)
    (hdim : topologicalKrullDim X ≤ 1)
    (hsq : i.ker ^ 2 = 0) :
    ∀ (M : Z.Modules),
      TauCeti.SheafOfModules.IsInvertible (R := Z.ringCatSheaf) M →
      ∃ L : X.Modules,
        TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) L ∧
        Nonempty ((Scheme.Modules.pullback i).obj L ≅ M) := by
  intro M hM
  letI := hi
  obtain ⟨hsurj_base, hsurj_H1⟩ := square_zero_units_H1_surjective i hdim hsq
  exact invertible_lift_of_H1_surjective i hsurj_base hsurj_H1 M hM

end HodgeAtoms
