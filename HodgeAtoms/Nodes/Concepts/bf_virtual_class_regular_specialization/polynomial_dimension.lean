module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Properties
public import TauCeti.Topology.KrullDimension.Local
public import TauCeti.Topology.PureDimension
import Mathlib.RingTheory.KrullDimension.Polynomial
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSequence.CechExplicitComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.fibre_rank

public section
open AlgebraicGeometry CategoryTheory TauCeti

namespace HodgeAtoms.Stack

universe u

/-- Adjoining m coordinates to an integral affine chart of dimension n
gives a finite type algebra with spectrum pure of dimension n + m. -/
theorem regularSpecialization_polynomialDimension {K : Type u} [Field K]
    {P : Scheme.{u}} [IsAffine P] [IsIntegral P]
    (p : P ⟶ Spec (CommRingCat.of K)) [Smooth p]
    {n : ℕ} (x : P) (hx : topologicalKrullDimAt P x = ↑(n : ℕ∞)) (m : ℕ) :
    letI : Algebra K Γ(P, ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop).hom.toAlgebra
    IsPureDimensional (n + m) (PrimeSpectrum (MvPolynomial (Fin m) Γ(P, ⊤))) ∧
      Algebra.FiniteType K (MvPolynomial (Fin m) Γ(P, ⊤)) := by
  letI : Algebra K Γ(P, ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop).hom.toAlgebra
  have hft : Algebra.FiniteType K Γ(P, ⊤) := by
    change ((Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop).hom.FiniteType
    rw [Stacks.ArtinSchreier.appTop_eq_appLE]
    exact p.finiteType_ΓSpecIso_inv_comp_appLE (isAffineOpen_top P)
  have : IsNoetherianRing Γ(P, ⊤) := Algebra.FiniteType.isNoetherianRing K _
  have h : IsPureDimensional n P := by
    apply isPureDimensional_iff_topologicalKrullDim_eq.mpr
    rw [Stacks.AlgebraicGeometry.topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible
      K P p x, ← tauCeti_topologicalKrullDimAt_eq_stacks, hx]
    rfl
  have hbase : ringKrullDim Γ(P, ⊤) = n := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact isPureDimensional_iff_topologicalKrullDim_eq.mp (h.homeomorph P.isoSpec.hom.homeomorph)
  refine ⟨isPureDimensional_iff_topologicalKrullDim_eq.mpr ?_, hft.trans inferInstance⟩
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, hbase, Nat.card_fin, Nat.cast_add]

end HodgeAtoms.Stack
