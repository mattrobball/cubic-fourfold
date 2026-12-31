module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.pullback_nonvanishing
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Affine
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import Mathlib.LinearAlgebra.Dimension.Finrank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.field_embedding.projective_line_degree_one_linear_forms

public section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A morphism `P¹_K ⟶ P^N_K` over `Spec K` pulling back `𝒪(1)` to `𝒪(1)` is a closed immersion. -/
@[blueprint "projective_line_degree_one_closed_immersion"]
theorem projectiveLineDegreeOneClosedImmersion
    (K : Type) [Field K] (N : ℕ)
    (h : Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K) ⟶
      Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K))
    (hOver : h ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) =
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 2) K))
    (hTwist : Nonempty
      ((Scheme.Modules.pullback h).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) 1) ≅
        Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) K) 1)) :
    IsClosedImmersion h := by
  obtain ⟨L, ψ, hIrrel, hSurj, hConst, hX, hEq⟩ :=
    projectiveLineDegreeOneLinearForms K N h hOver hTwist
  rw [hEq]
  exact AlgebraicGeometry.Proj.isClosedImmersion_map ψ hIrrel hSurj

end HodgeAtoms
