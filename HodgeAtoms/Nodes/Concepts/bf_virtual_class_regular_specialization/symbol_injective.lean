module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Properties
public import TauCeti.Topology.KrullDimension.Local
public import TauCeti.RingTheory.Ideal.AssociatedGraded
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen
import StacksFrontier.AlgebraicGeometry.Pushout.ClosedImmersionIntegral
import HodgeAtoms.Nodes.Concepts.vistoli_affine_cone_boundary.DoubleReesDim
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.fibre_rank

public section

open AlgebraicGeometry CategoryTheory TauCeti

namespace HodgeAtoms.Stack

universe u

/-- On an integral affine chart, generators of the ideal of an integral closed
centre are independent in the graded ring when their number is the dimension
drop measured at a point of the centre. -/
theorem regularSpecialization_symbolInjective_of_smooth
    {K : Type u} [Field K] {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    [IsIntegral X] [IsIntegral Y] (j : X ⟶ Y) [IsClosedImmersion j]
    (p : Y ⟶ Spec (CommRingCat.of K)) [Smooth p]
    {n c : ℕ} (x : X) (hx : topologicalKrullDimAt X x = ↑(n : ℕ∞))
    (hy : topologicalKrullDimAt Y (j x) = ↑((n + c : ℕ) : ℕ∞))
    (v : Fin c → Γ(Y, ⊤))
    (hv : ∀ i, v i ∈ j.ker.ideal ⟨⊤, isAffineOpen_top Y⟩)
    (hgen : j.ker.ideal ⟨⊤, isAffineOpen_top Y⟩ ≤ Ideal.span (Set.range v)) :
    Function.Injective (Ideal.AssociatedGraded.mvPolynomialHom
      (j.ker.ideal ⟨⊤, isAffineOpen_top Y⟩) hv) := by
  have dim {Z : Scheme.{u}} [IsIntegral Z] [IsAffine Z]
      (f : Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType f] (z : Z) {d : ℕ}
      (hz : topologicalKrullDimAt Z z = ↑(d : ℕ∞)) :
      IsPureDimensional d (PrimeSpectrum Γ(Z, ⊤)) := by
    have h : IsPureDimensional d Z := by
      apply isPureDimensional_iff_topologicalKrullDim_eq.mpr
      rw [Stacks.AlgebraicGeometry.topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible
        K Z f z, ← tauCeti_topologicalKrullDimAt_eq_stacks, hz]
      rfl
    exact h.homeomorph Z.isoSpec.hom.homeomorph
  letI : Algebra K Γ(Y, ⊤) :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ p.appLE ⊤ ⊤ le_top).hom.toAlgebra
  have : Algebra.FiniteType K Γ(Y, ⊤) :=
    p.finiteType_ΓSpecIso_inv_comp_appLE (isAffineOpen_top Y)
  have hp : (j.ker.ideal ⟨⊤, isAffineOpen_top Y⟩).IsPrime := by
    rw [← j.ker_appTop_eq_ideal_ker]
    exact RingHom.ker_isPrime _
  refine regularSpecialization_symbolInjective (K := K) _ v hv hgen (dim p (j x) hy) ?_
  rw [← j.ker_appTop_eq_ideal_ker]
  let e := RingHom.quotientKerEquivOfSurjective
    (Stacks.Pushout.surjective_appTop_of_isClosedImmersion j)
  exact (dim (j ≫ p) x hx).homeomorph (PrimeSpectrum.homeomorphOfRingEquiv e.symm)

end HodgeAtoms.Stack
