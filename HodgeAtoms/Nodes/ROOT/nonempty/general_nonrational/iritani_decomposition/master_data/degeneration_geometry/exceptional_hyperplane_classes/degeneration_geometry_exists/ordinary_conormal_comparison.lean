module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra_public.ConormalComparisonIso_api2.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra.regular_sequence_conormal_comparison
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- For a regular closed immersion given by ideal-sheaf data `Z` on a scheme `X` over a
scheme `S`, the conormal comparison holds over every affine open `U` of `X`: the canonical
map `Sym_{A/I}(I/I²) ⟶ ⊕ₙ Iⁿ/Iⁿ⁺¹`, for `A = 𝒪_X(U)` and `I = Z.ideal U`, is an isomorphism
of graded `A/I`-algebras. This is `HodgeAtoms.regular_immersion_conormal_algebra` without
its complex finite-type hypotheses, which the proof does not use. -/
@[blueprint "ordinary_conormal_comparison"]
theorem ordinaryConormalComparison {S : Scheme} (X : Over S) (Z : X.left.IdealSheafData)
    (hRegular : IsRegularClosedImmersion Z.subschemeι) (U : X.left.affineOpens) :
    ConormalComparisonIso (Z.ideal U) := by
  have := hRegular.1
  have hlocal : ∀ z : Z.subscheme, ∃ V : X.left.affineOpens,
      Z.subschemeι z ∈ (V : X.left.Opens) ∧
      ConormalComparisonIso (Z.subschemeι.ker.ideal V) := fun z => by
    obtain ⟨V, hzV, rs, hrs, hspan⟩ := hRegular.2 z
    obtain ⟨φ, ⟨hφ, _hgraded⟩⟩ :=
      HodgeAtoms.regular_sequence_conormal_comparison rs hrs.toIsWeaklyRegular
    exact ⟨V, hzV, hspan ▸ ⟨φ, hφ⟩⟩
  have h := HodgeAtoms.conormal_comparison_iso_of_local Z.subschemeι hlocal U
  simpa using h

end HodgeAtoms
