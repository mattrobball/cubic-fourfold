module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points.zero_locus
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points.child1.homeomorphism.zero_locus_complex_point_homeomorph
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold
public import TauCeti.Topology.Algebra.Projectivization.ZeroLocus
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Other.AlgebraicGeometry.ComplexPoint.Basic
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points_compact_topology

public section

open Topology HodgeAtoms
open scoped Manifold ContDiff





/-- For every smooth cubic fourfold in `P^5(ℂ)`, the projective zero-locus realization `X₀`, with
its quotient-induced topology, is compact, Hausdorff, second countable, and a topological manifold
of real dimension eight; the analytic complex-point space `X` is second countable; and `X₀` and `X`
are homeomorphic by the projective-coordinate comparison. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_points_compact_topology"]
theorem «def.ROOT.nonempty.noether_lefschetz_general.complex_points_compact_topology»
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    let X₀ : TopCat := cubicFourfoldComplexPoints F hF hhom
    let X : TopCat :=
      AlgebraicGeometry.complexAnalytification.obj
        («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    CompactSpace X₀ ∧ T2Space X₀ ∧
      SecondCountableTopology X₀ ∧ SecondCountableTopology X ∧
      (∃ (charts : ChartedSpace (Fin 8 → ℝ) X₀),
        letI := charts
        IsManifold 𝓘(ℝ, Fin 8 → ℝ) 0 X₀) ∧
      Nonempty (X₀ ≃ₜ X) := by
  have hTopology :
      (AlgebraicGeometry.ComplexProjectiveSpace.instTopologicalSpace 5 :
        TopologicalSpace (Projectivization ℂ (Fin 6 → ℂ))) =
          (TopologicalSpace.coinduced (Projectivization.mk' ℂ) inferInstance) := rfl
  have _hAnalytic :=
    «def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold»
      F hF hhom hsmooth
  have hProjective :
      letI : TopologicalSpace (Projectivization ℂ (Fin 6 → ℂ)) :=
        TopologicalSpace.coinduced (Projectivization.mk' ℂ) inferInstance
      CompactSpace (Projectivization ℂ (Fin 6 → ℂ)) ∧
        T2Space (Projectivization ℂ (Fin 6 → ℂ)) :=
    ⟨Projectivization.instCompactSpace, Projectivization.instT2Space⟩
  have hCompact :=
    «def.ROOT.nonempty.noether_lefschetz_general.complex_points_compact_topology.concrete_space_compact»
      F hF hhom hsmooth hTopology hProjective.1
  have hHausdorff :=
    «def.ROOT.nonempty.noether_lefschetz_general.complex_points_compact_topology.concrete_space_hausdorff»
      F hF hhom hsmooth hTopology hProjective.2
  have hSecondCountable :=
    «def.ROOT.nonempty.noether_lefschetz_general.complex_points_compact_topology.concrete_space_second_countable»
      F hF hhom hsmooth hTopology hCompact
  have hRealManifold :=
    «def.ROOT.nonempty.noether_lefschetz_general.complex_points_compact_topology.real_dimension_eight_manifold»
      F hF hhom hsmooth
  exact ⟨hCompact, hHausdorff, hSecondCountable.1, hSecondCountable.2, hRealManifold,
    zeroLocusComplexPointHomeomorph F hF hhom⟩
