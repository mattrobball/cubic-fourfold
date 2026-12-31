module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
import TauCeti.Geometry.Manifold.Complex.InverseFunction
import TauCeti.Geometry.Manifold.Complex.Orientation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class.holomorphic_regular_point_local_index.local_chart_class_index
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class.holomorphic_regular_point_local_index.isolating_neighborhood
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.chartLocalClass
import Mathlib.Algebra.Homology.Monoidal

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- A holomorphic map between compact complex manifolds of the same dimension has local index one
at any point where its complex manifold differential is bijective, provided the two Tau Ceti
orientations have the normalized complex chart local classes. -/
@[blueprint "holomorphic_regular_point_local_index"]
theorem holomorphic_regular_point_local_index
    (k : ℕ) (A B : Type)
    [TopologicalSpace A] [CompactSpace A] [T2Space A]
    [TopologicalSpace B] [CompactSpace B] [T2Space B]
    [ChartedSpace (Fin k → ℂ) A] [IsManifold 𝓘(ℂ, Fin k → ℂ) ω A]
    [ChartedSpace (Fin k → ℂ) B] [IsManifold 𝓘(ℂ, Fin k → ℂ) ω B]
    [ChartedSpace (Fin (2 * k) → ℝ) A]
    [ChartedSpace (Fin (2 * k) → ℝ) B]
    (oA : TauCeti.HomologicalOrientation A (Fin (2 * k) → ℝ) (2 * k))
    (oB : TauCeti.HomologicalOrientation B (Fin (2 * k) → ℝ) (2 * k))
    (hA : ∀ (z : A) (φ : OpenPartialHomeomorph A (Fin k → ℂ)),
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin k → ℂ) ω A →
      ∀ hz : z ∈ φ.source,
        (relativeHomologyProjection ℤ (pointComplementPair z) (2 * k)).hom
          ((TauCeti.uliftIntHomologyIso (TopCat.of A) (2 * k)).hom
            (oA.fundamentalClass (Module.finrank_fin_fun ℝ))) =
          chartLocalClass k φ z hz)
    (hB : ∀ (z : B) (φ : OpenPartialHomeomorph B (Fin k → ℂ)),
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin k → ℂ) ω B →
      ∀ hz : z ∈ φ.source,
        (relativeHomologyProjection ℤ (pointComplementPair z) (2 * k)).hom
          ((TauCeti.uliftIntHomologyIso (TopCat.of B) (2 * k)).hom
            (oB.fundamentalClass (Module.finrank_fin_fun ℝ))) =
          chartLocalClass k φ z hz)
    (f : C(A, B))
    (hf : ContMDiff 𝓘(ℂ, Fin k → ℂ) 𝓘(ℂ, Fin k → ℂ) ω f)
    (x : A)
    (hreg : Function.Bijective (mfderiv 𝓘(ℂ, Fin k → ℂ) 𝓘(ℂ, Fin k → ℂ) f x)) :
    oA.localIndex oB f x = 1 := by
  have hmd : MDifferentiableOn 𝓘(ℂ, Fin k → ℂ) 𝓘(ℂ, Fin k → ℂ) f Set.univ := by
    intro y hy
    exact (hf y).mdifferentiableAt (by simp)
  have hlocal : IsLocalDiffeomorphAt 𝓘(ℂ, Fin k → ℂ) 𝓘(ℂ, Fin k → ℂ) ω f x := by
    exact MDifferentiableOn.isLocalDiffeomorphAt_of_bijective_mfderiv
      hmd Filter.univ_mem hreg
  obtain ⟨U, hUo, hxU, hU⟩ :=
    holomorphic_regular_point_local_index_isolating_neighborhood k A B f x hlocal
  exact holomorphic_regular_point_local_index_local_chart_class_index
    k A B oA oB f x hlocal
    (chartAt (Fin k → ℂ) x) (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source _ x)
    (chartAt (Fin k → ℂ) (f x)) (IsManifold.chart_mem_maximalAtlas (f x))
    (mem_chart_source _ (f x)) U hUo hxU hU
    (hA x _ (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source _ x))
    (hB (f x) _ (IsManifold.chart_mem_maximalAtlas (f x)) (mem_chart_source _ (f x)))

end HodgeAtoms
