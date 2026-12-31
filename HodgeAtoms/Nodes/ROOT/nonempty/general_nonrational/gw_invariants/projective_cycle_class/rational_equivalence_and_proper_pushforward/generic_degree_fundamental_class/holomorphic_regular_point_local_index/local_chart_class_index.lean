module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
import TauCeti.Geometry.Manifold.Complex.Orientation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class.holomorphic_regular_point_local_index.projected_fundamental_class_local_orientation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class.holomorphic_regular_point_local_index.local_orientation_chart_index
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.chartLocalClass
import Mathlib.Algebra.Homology.Monoidal

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The local index is one when the source and target fundamental classes have the normalized
complex chart local classes at the point and its image, and the map is a local biholomorphism. -/
@[blueprint "holomorphic_regular_point_local_index.local_chart_class_index"]
theorem holomorphic_regular_point_local_index_local_chart_class_index
    (k : ℕ) (A B : Type)
    [TopologicalSpace A] [CompactSpace A] [T2Space A]
    [TopologicalSpace B] [CompactSpace B] [T2Space B]
    [ChartedSpace (Fin k → ℂ) A] [IsManifold 𝓘(ℂ, Fin k → ℂ) ω A]
    [ChartedSpace (Fin k → ℂ) B] [IsManifold 𝓘(ℂ, Fin k → ℂ) ω B]
    [ChartedSpace (Fin (2 * k) → ℝ) A]
    [ChartedSpace (Fin (2 * k) → ℝ) B]
    (oA : TauCeti.HomologicalOrientation A (Fin (2 * k) → ℝ) (2 * k))
    (oB : TauCeti.HomologicalOrientation B (Fin (2 * k) → ℝ) (2 * k))
    (f : C(A, B)) (x : A)
    (hlocal : IsLocalDiffeomorphAt 𝓘(ℂ, Fin k → ℂ) 𝓘(ℂ, Fin k → ℂ) ω f x)
    (φ : OpenPartialHomeomorph A (Fin k → ℂ))
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin k → ℂ) ω A)
    (hx : x ∈ φ.source)
    (ψ : OpenPartialHomeomorph B (Fin k → ℂ))
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin k → ℂ) ω B)
    (hy : f x ∈ ψ.source)
    (U : Set A) (hUo : IsOpen U) (hxU : x ∈ U)
    (hU : ∀ z ∈ U, f z = f x → z = x)
    (hA : (relativeHomologyProjection ℤ (pointComplementPair x) (2 * k)).hom
      ((TauCeti.uliftIntHomologyIso (TopCat.of A) (2 * k)).hom
        (oA.fundamentalClass (Module.finrank_fin_fun ℝ))) = chartLocalClass k φ x hx)
    (hB : (relativeHomologyProjection ℤ (pointComplementPair (f x)) (2 * k)).hom
      ((TauCeti.uliftIntHomologyIso (TopCat.of B) (2 * k)).hom
        (oB.fundamentalClass (Module.finrank_fin_fun ℝ))) = chartLocalClass k ψ (f x) hy) :
    oA.localIndex oB f x = 1 := by
  have hA' := projected_fundamental_class_local_orientation k A oA φ x hx hA
  have hB' := projected_fundamental_class_local_orientation k B oB ψ (f x) hy hB
  exact holomorphic_regular_point_local_index_local_orientation_chart_index k A B oA oB f x
    hlocal φ hφ hx ψ hψ hy U hUo hxU hU hA' hB'

end HodgeAtoms
