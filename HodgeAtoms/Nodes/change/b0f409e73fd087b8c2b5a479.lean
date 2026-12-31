module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.projective_space_trace_pairing.monomial_cech_cohomology.child2
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.projective_space_trace_pairing.monomial_cech_cohomology.vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.projective_space_trace_pairing.monomial_cech_cohomology.degree_zero_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.projective_space_trace_pairing.monomial_cech_cohomology.top_degree_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.projective_space_trace_pairing.monomial_cech_cohomology.finite_dimension_and_empty_cases

public section

open AlgebraicGeometry CategoryTheory
open scoped BigOperators

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- For the complex projective line $\mathbb{P}^1$ ($N = 1$) and any integer twist $k \in \mathbb{Z}$, the sheaf cohomology of $\mathcal{O}_{\mathbb{P}^1}(k)$ vanishes outside degrees $0$ and $1$, is finite-dimensional in every nonnegative degree, has degree-$0$ cohomology with $\mathbb{C}$-basis given by the explicit Čech Laurent-monomial basis family `(cechMonomialBasisFamily 1 k).1` indexed by nonnegative exponent pairs of degree $k$ (empty and subsingleton when $k < 0$), and has degree-$1$ cohomology with $\mathbb{C}$-basis given by the explicit Čech Laurent-monomial basis family `(cechMonomialBasisFamily 1 k).2` indexed by degree-$k$ exponent pairs with both exponents negative (empty and subsingleton when $-2 < k$). -/
@[blueprint "change.b0f409e73fd087b8c2b5a479"]
lemma monomial_cech_cohomology_one (k : ℤ) :
    let A := MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) ℂ
    let p := Proj.toSpecZero A ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (A 0)))
    letI : (Proj A).Over (Spec (.of ℂ)) := ⟨p⟩
    let F := Proj.twistingSheaf A k
    let H : ℤ → Type := fun q =>
      if 0 ≤ q then TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F q.toNat else Fin 0 → ℂ
    let E₀ := {a : Fin (1 + 1) → ℤ // (∀ j, 0 ≤ a j) ∧ (∑ j, a j) = k}
    let Eₙ := {a : Fin (1 + 1) → ℤ // (∀ j, a j < 0) ∧ (∑ j, a j) = k}
    let b₀ := (cechMonomialBasisFamily 1 k).1
    let bₙ := (cechMonomialBasisFamily 1 k).2
    (∀ q : ℤ, (q < 0 ∨ (1 : ℤ) < q ∨ (0 < q ∧ q < (1 : ℕ))) →
      Subsingleton (H q)) ∧
    (LinearIndependent ℂ b₀ ∧ Submodule.span ℂ (Set.range b₀) = ⊤) ∧
    (LinearIndependent ℂ bₙ ∧ Submodule.span ℂ (Set.range bₙ) = ⊤) ∧
    (∀ q : ℕ, FiniteDimensional ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F q)) ∧
    (k < 0 → IsEmpty E₀ ∧ Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F 0)) ∧
    ((-(1 : ℕ) : ℤ) - 1 < k → IsEmpty Eₙ ∧ Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F 1)) := by
  classical
  dsimp only
  refine ⟨?_, ⟨⟨?_, ?_⟩, ⟨⟨?_, ?_⟩, ⟨?_, ⟨?_, ?_⟩⟩⟩⟩⟩
  · exact HodgeAtoms.monomialCohomologyVanishing 1 k
  · exact (HodgeAtoms.monomialCohomologyDegreeZeroBasis 1 (by decide) k).1
  · exact (HodgeAtoms.monomialCohomologyDegreeZeroBasis 1 (by decide) k).2
  · exact (HodgeAtoms.monomialCohomologyTopDegreeBasisOfOneLe 1 (by decide) k).1
  · exact (HodgeAtoms.monomialCohomologyTopDegreeBasisOfOneLe 1 (by decide) k).2
  · exact (HodgeAtoms.monomialCohomologyFiniteAndEmptyCases 1 (by decide) k).1
  · exact (HodgeAtoms.monomialCohomologyFiniteAndEmptyCases 1 (by decide) k).2.1
  · exact (HodgeAtoms.monomialCohomologyFiniteAndEmptyCases 1 (by decide) k).2.2

end HodgeAtoms
