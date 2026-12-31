module

public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.SmoothEmbedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family.exceptional_stage_normal_class.stage_gysin_pullback

/-!
# The class of an invariant divisor of a smooth complex scheme on a Borel stage
-/

public section

open AlgebraicGeometry CategoryTheory Bundle Set Manifold
open scoped Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)

local notation "affineSection" => fun (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (s : ℕ) (i : Fin (s + 1)) (p : (Fin s → ℂ) × Y) =>
  let v : Fin (s + 1) → ℂ := i.insertNth 1 p.1
  (TauCeti.BalancedProduct.mk ℂˣ (E := {v : Fin (s + 1) → ℂ // v ≠ 0})
    ⟨v, by
      change v ≠ 0
      intro h
      have hz := congrFun h i
      simp [v] at hz⟩ p.2 : borelApproximation Y s)

/-- The derivative of a holomorphic map with a holomorphic inverse is surjective. -/
private theorem surjective_mfderiv_of_inverse {m : ℕ} {M M' : Type} [TopologicalSpace M]
    [ChartedSpace (Fin m → ℂ) M] [TopologicalSpace M'] [ChartedSpace (Fin m → ℂ) M'] {φ : M → M'}
    {ψ : M' → M} (hφ : MDifferentiable 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin m → ℂ) φ)
    (hψ : MDifferentiable 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin m → ℂ) ψ) (h : ∀ x, φ (ψ x) = x)
    (h' : ∀ y, ψ (φ y) = y) (y : M) :
    Function.Surjective (mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin m → ℂ) φ y) := by
  have key (x : M') : Function.Surjective
      (mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin m → ℂ) φ (ψ x)) := by
    have h1 := mfderiv_comp x (hφ (ψ x)) (hψ x)
    have h2 : φ ∘ ψ = id := funext h
    rw [h2, mfderiv_id] at h1
    intro v
    exact ⟨mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin m → ℂ) ψ x v, (DFunLike.congr_fun h1 v).symm⟩
  have h3 := key (φ y)
  rwa [h' y] at h3

/-- Restriction in Borel cohomology along two equal maps. -/
private theorem borelRestriction_congr_map {Y Y' : Type} [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] [TopologicalSpace Y'] [MulAction ℂˣ Y'] [ContinuousSMul ℂˣ Y']
    {f g : C(Y, Y')} (hfg : f = g) (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y)
    (hg : ∀ (t : ℂˣ) (y : Y), g (t • y) = t • g y) (k : ℕ) :
    borelRestriction (ModuleCat.of ℂ ℂ) f hf k = borelRestriction (ModuleCat.of ℂ ℂ) g hg k := by
  subst hfg
  rfl

variable {D W W' : Over S} [MulAction ℂˣ (ComplexPoint D)] [ContinuousSMul ℂˣ (ComplexPoint D)]
  [MulAction ℂˣ (ComplexPoint W)] [ContinuousSMul ℂˣ (ComplexPoint W)]
  [MulAction ℂˣ (ComplexPoint W')] [ContinuousSMul ℂˣ (ComplexPoint W')]
  (ι : D ⟶ W) (hι : ∀ (t : ℂˣ) (y : ComplexPoint D),
    Point.continuousMap ι (t • y) = t • Point.continuousMap ι y)
  (α : W ≅ W') (hα : ∀ (t : ℂˣ) (y : ComplexPoint W),
    Point.continuousMap α.hom (t • y) = t • Point.continuousMap α.hom y)
  (j : D ⟶ W') (hj : ∀ (t : ℂˣ) (y : ComplexPoint D),
    Point.continuousMap j (t • y) = t • Point.continuousMap j y) (hjα : ι ≫ α.hom = j)
  (L : ComplexPoint W' → Type) [∀ y, AddCommGroup (L y)] [∀ y, Module ℂ (L y)]
  [∀ y, TopologicalSpace (L y)] [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L]
  [VectorBundle ℂ ℂ L] (ρ : ∀ (t : ℂˣ) (y : ComplexPoint W'), L y →L[ℂ] L (t • y))
  (h₁ : ∀ (y : ComplexPoint W') (v : L y),
    (⟨(1 : ℂˣ) • y, ρ 1 y v⟩ : TotalSpace ℂ L) = ⟨y, v⟩)
  (hₘ : ∀ (s t : ℂˣ) (y : ComplexPoint W') (v : L y),
    (⟨(s * t) • y, ρ (s * t) y v⟩ : TotalSpace ℂ L) = ⟨s • t • y, ρ s (t • y) (ρ t y v)⟩)
  (hc : Continuous (fun p : ℂˣ × TotalSpace ℂ L =>
    (⟨p.1 • p.2.1, ρ p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ L)))

include α hα hjα in
/-- **The normal class of an invariant divisor of a smooth complex scheme.** This is
`stage_gysin_one_restriction` for the complex points of a closed immersion `ι : D ⟶ W`, when the
line bundle and its invariant section live on a scheme `W'` isomorphic to `W`. -/
theorem stage_gysin_one_restriction_of_iso {m c s : ℕ} (hs : 2 ≤ s)
    [SmoothOfRelativeDimension m W.hom] [SmoothOfRelativeDimension m W'.hom]
    [T2Space (borelApproximation (ComplexPoint D) s)]
    [CompactSpace (borelApproximation (ComplexPoint D) s)]
    [T2Space (borelApproximation (ComplexPoint W) s)]
    [CompactSpace (borelApproximation (ComplexPoint W) s)]
    [ChartedSpace (Fin c → ℂ) (borelApproximation (ComplexPoint D) s)]
    [ChartedSpace (Fin (c + 1) → ℂ) (borelApproximation (ComplexPoint W) s)]
    [IsManifold 𝓘(ℂ, Fin c → ℂ) ω (borelApproximation (ComplexPoint D) s)]
    [IsManifold 𝓘(ℂ, Fin (c + 1) → ℂ) ω (borelApproximation (ComplexPoint W) s)]
    (σ : ∀ y, L y) (hinv : ∀ (t : ℂˣ) (y : ComplexPoint W'), ρ t y (σ y) = σ (t • y))
    (hzero : ∀ y, σ y = 0 ↔ y ∈ range (Point.map j))
    (hcoord : ∀ y₀, ContMDiffOn 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ) ω
        (fun z ↦ (trivializationAt ℂ L y₀ ⟨z, σ z⟩).2) (trivializationAt ℂ L y₀).baseSet ∧
      ∀ z ∈ (trivializationAt ℂ L y₀).baseSet, σ z = 0 →
        mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ) (fun z ↦ (trivializationAt ℂ L y₀ ⟨z, σ z⟩).2) z ≠ 0)
    (haff : ∀ i : Fin (s + 1), IsLocalDiffeomorph (N := borelApproximation (ComplexPoint W) s)
      (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin m → ℂ)) 𝓘(ℂ, Fin (c + 1) → ℂ) ω
      (affineSection (ComplexPoint W) s i))
    (hemb : IsSmoothEmbedding 𝓘(ℂ, Fin c → ℂ) 𝓘(ℂ, Fin (c + 1) → ℂ) ω
      (borelApproximationMap (Point.continuousMap ι) hι s)) :
    letI := complexChartRealCharts c (borelApproximation (ComplexPoint D) s)
    letI := complexChartRealCharts (c + 1) (borelApproximation (ComplexPoint W) s)
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (borelApproximationMap (Point.continuousMap ι) hι s) 2).hom
      (bettiOrientedGysinPushforward ℂ (2 * c) (2 * (c + 1)) _ _
        (complexChartTauOrientationData c (borelApproximation (ComplexPoint D) s))
        (complexChartTauOrientationData (c + 1) (borelApproximation (ComplexPoint W) s))
        (borelApproximationMap (Point.continuousMap ι) hι s) 0 2 (by omega)
        (TopCat.singularCohomologyZeroOne (k := ℂ) (borelApproximation (ComplexPoint D) s))) =
      (borelStabilityEquiv (ModuleCat.of ℂ ℂ) (ComplexPoint D) 2 s hs).symm
        ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap j) hj 2).hom
          (equivariantFirstChernClass (ComplexPoint W') L ρ h₁ hₘ hc)) := by
  have hhom (y : ComplexPoint W) : Point.continuousMap α.hom y = Point.map α.hom y := rfl
  have hleft (y : ComplexPoint W) : Point.map α.inv (Point.map α.hom y) = y := by
    rw [← Point.map_comp_apply, Iso.hom_inv_id, Point.map_id]
  have hright (y : ComplexPoint W') : Point.map α.hom (Point.map α.inv y) = y := by
    rw [← Point.map_comp_apply, Iso.inv_hom_id, Point.map_id]
  have hφd : ContMDiff 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin m → ℂ) ω (Point.continuousMap α.hom) :=
    complexPoint_map_contMDiff W W' α.hom m m
  have hψd : ContMDiff 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin m → ℂ) ω (Point.map α.inv) :=
    complexPoint_map_contMDiff W' W α.inv m m
  have hcomp (y : ComplexPoint D) : Point.map j y = Point.map α.hom (Point.map ι y) := by
    rw [← hjα, Point.map_comp_apply]
  have hmaps : (Point.continuousMap α.hom).comp (Point.continuousMap ι) = Point.continuousMap j :=
    ContinuousMap.ext fun y ↦ (hcomp y).symm
  refine (stage_gysin_one_restriction_comp (Point.continuousMap ι) hι (Point.continuousMap α.hom)
    hα L ρ h₁ hₘ hc hs hφd
    (surjective_mfderiv_of_inverse (hφd.mdifferentiable (by simp)) (hψd.mdifferentiable (by simp))
      hright hleft) σ hinv (fun y ↦ ?_) (fun y₀ ↦ (hcoord y₀).1) (fun y₀ ↦ (hcoord y₀).2)
    haff hemb).trans ?_
  · refine (hzero _).trans ⟨?_, ?_⟩
    · rintro ⟨x, hx⟩
      refine ⟨x, ?_⟩
      have h1 : Point.map α.hom (Point.map ι x) = Point.map α.hom y := (hcomp x).symm.trans hx
      exact (hleft _).symm.trans ((congrArg (Point.map α.inv) h1).trans (hleft y))
    · rintro ⟨x, rfl⟩
      exact ⟨x, hcomp x⟩
  · exact congrArg (borelStabilityEquiv (ModuleCat.of ℂ ℂ) (ComplexPoint D) 2 s hs).symm
      (congrArg (fun r ↦ r.hom (equivariantFirstChernClass (ComplexPoint W') L ρ h₁ hₘ hc))
        (borelRestriction_congr_map hmaps _ hj 2))

end HodgeAtoms
