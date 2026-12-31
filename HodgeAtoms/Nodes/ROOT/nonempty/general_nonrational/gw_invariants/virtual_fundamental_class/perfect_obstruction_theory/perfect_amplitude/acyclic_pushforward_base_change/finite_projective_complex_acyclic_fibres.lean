module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Homology.ModuleCat.BaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.acyclic_pushforward_base_change.finite_projective_complex_positive_homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.acyclic_pushforward_base_change.finite_projective_complex_degree_zero_projective

public section

open CategoryTheory

namespace HodgeAtoms

universe u

/-- Positive fibre cohomology detects whether a bounded nonnegative complex of finite
projectives has cohomology only in degree zero. -/
@[blueprint "finite_projective_complex_acyclic_fibres"]
theorem finiteProjectiveComplexAcyclicFibres {R : Type u} [CommRing R]
    (P : CochainComplex (ModuleCat.{u} R) ℤ) (b : ℕ)
    (hLower : P.IsStrictlyGE 0) (hUpper : P.IsStrictlyLE (b : ℤ))
    (hTerms : ∀ j, Module.Finite R (P.X j) ∧ Module.Projective R (P.X j))
    (hFibres : ∀ (p : PrimeSpectrum R) (i : ℕ), 1 ≤ i →
      Subsingleton ((((ModuleCat.extendScalars.{u, u, u}
        (algebraMap R p.asIdeal.ResidueField)).mapHomologicalComplex (.up ℤ)).obj
        P).homology (i : ℤ))) :
    Module.Finite R (P.homology 0) ∧ Module.Projective R (P.homology 0) ∧
    ∀ i : ℕ, 1 ≤ i → Subsingleton (P.homology (i : ℤ)) := by
  have hPositive := finiteProjectiveComplexPositiveHomology P b hLower hUpper hTerms hFibres
  have hZero := finiteProjectiveComplexDegreeZeroProjective P b hLower hUpper hTerms hPositive
  exact ⟨hZero.1, hZero.2, hPositive⟩

end HodgeAtoms
