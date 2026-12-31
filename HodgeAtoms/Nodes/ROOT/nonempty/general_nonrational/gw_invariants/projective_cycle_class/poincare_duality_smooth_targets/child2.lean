module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.child1
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.AlgebraicGeometry.Scheme

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Set

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms.Nodes

/-- The pure-dimension cap map on the whole space, built from the components.
When every component has the same complex dimension `mm`, a class
`β ∈ H^{2mm-2t}(X(ℂ); ℚ)` is sent to
`∑_a i_{a*}(i_a^*β ∩ [X_a]_ℚ)`, where `i_a^*` is the Tau Ceti restriction,
`∩ [X_a]_ℚ` is `rationalCapWithFundamentalClass` for the orientation of the
`a`-th component, and `i_{a*}` is the singular homology pushforward. By the
projection formula this is `β ∩ [X]_ℚ` for
`[X]_ℚ = ∑_a i_{a*}[X_a]_ℚ`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.child2"]
noncomputable def rationalPureCap
    (n : ℕ)
    (r : ℕ) (m : Fin r → ℕ)
    (XC : Set (Projectivization ℂ (Fin (n + 1) → ℂ)))
    (Xa : Fin r → Set (Projectivization ℂ (Fin (n + 1) → ℂ)))
    (hsub : ∀ a, Xa a ⊆ XC)
    [hProj : TopologicalSpace (Projectivization ℂ (Fin (n + 1) → ℂ))]
    (hT2 : ∀ a, T2Space ↥(Xa a))
    (hChart : ∀ a, ChartedSpace (Fin (2 * m a) → ℝ) ↥(Xa a))
    (hCompact : ∀ a, CompactSpace ↥(Xa a))
    (o : ∀ a, @TauCeti.HomologicalOrientation ↥(Xa a) (Fin (2 * m a) → ℝ) inferInstance (hT2 a) inferInstance inferInstance inferInstance (hChart a)
      (2 * m a))
    (mm : ℕ) (hm : ∀ a, m a = mm) (t : ℕ) (ht : t ≤ mm) :
    (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)
      (2 * mm - 2 * t)).obj (Opposite.op (TopCat.of ↥XC)) →ₗ[ℚ]
      AlgebraicTopology.Singular.Homology ℚ (TopCat.of ↥XC) (2 * t) :=
  Finset.sum Finset.univ fun a =>
    (AlgebraicTopology.Singular.homologyMap ℚ (2 * t)
      (TopCat.ofHom (ContinuousMap.inclusion (hsub a)))).comp
      ((@HodgeAtoms.Nodes.rationalCapWithFundamentalClass (2 * m a) ↥(Xa a)
        inferInstance (hT2 a) (hChart a) (hCompact a) (o a)
        (2 * mm - 2 * t) (2 * t)
        (by
          rw [← hm a] at ht
          rw [← hm a]
          exact Nat.sub_add_cancel (Nat.mul_le_mul_left 2 ht))).comp
        ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)
          (2 * mm - 2 * t)).map (TopCat.ofHom (ContinuousMap.inclusion (hsub a))).op).hom)

end HodgeAtoms.Nodes
