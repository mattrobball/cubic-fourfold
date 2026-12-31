module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
public import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.general_chain_coefficient_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_comparison

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.native_integral_cup_evaluation_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.chartLocalClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class_public.analytic_manifold_orientation_fundamental_class
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.GroupTheory.Complement
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Separation.GDelta
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import TauCeti.CategoryTheory.Linear.Int
import TauCeti.Geometry.Manifold.Morse.CWModel

@[expose] public section

open CategoryTheory AlgebraicTopology.Singular
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Topological Poincaré duality for the complex points of a smooth connected
projective variety.  The orientation is a Tau Ceti homological orientation `o` and the
integral fundamental class is Tau Ceti's `o.fundamentalClass`, read in HodgeConjecture's
`H_{2N}(X; ℤ)` through `TauCeti.uliftIntHomologyIso`.  Cohomology is the native Tau Ceti singular
cohomology; its degree is extended by zero in negative degrees.  The cup pairing
is the Alexander--Whitney pairing and Kronecker evaluation on the orientation
class, in the native comparison and normalization used by
`poincare_cup_product_nondegenerate`. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality"]
theorem topological_duality (N : ℕ)
    (Y : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y.left]
    [AlgebraicGeometry.SmoothOfRelativeDimension N Y.hom]
    [AlgebraicGeometry.IsProjective Y.hom] :
    let X := AlgebraicGeometry.ComplexPoint Y
    let T := TopCat.of X
    ((CompactSpace X ∧ ConnectedSpace X ∧ T2Space X ∧ SecondCountableTopology X ∧
        IsManifold 𝓘(ℂ, Fin N → ℂ) ω X) ∧
      (∀ φ ψ : OpenPartialHomeomorph X (Fin N → ℂ),
        φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin N → ℂ) ω X →
        ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin N → ℂ) ω X →
        ∀ w ∈ φ.target ∩ φ.symm ⁻¹' ψ.source,
          0 < LinearMap.det ((fderiv ℝ (ψ ∘ φ.symm) w : (Fin N → ℂ) →L[ℝ] (Fin N → ℂ)) :
            (Fin N → ℂ) →ₗ[ℝ] (Fin N → ℂ))) ∧
      (∀ (y : X) (φ : OpenPartialHomeomorph X (Fin N → ℂ)),
        φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin N → ℂ) ω X →
        ∀ hy : y ∈ φ.source, Function.Bijective (fun n : ℤ => n • chartLocalClass N φ y hy)) ∧
      ∃! c : Homology ℤ T (2 * N),
        ∀ (y : X) (φ : OpenPartialHomeomorph X (Fin N → ℂ)),
          φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin N → ℂ) ω X →
          ∀ hy : y ∈ φ.source,
            (relativeHomologyProjection ℤ (pointComplementPair y) (2 * N)).hom c =
              chartLocalClass N φ y hy) ∧
    (∀ k : ℕ, FiniteDimensional ℂ
      ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) k).obj (Opposite.op T))) ∧
    (∀ k : ℕ, 2 * N < k → Subsingleton
      ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) k).obj (Opposite.op T))) ∧
    (∀ k : ℤ, k < 0 →
      (if hk : 0 ≤ k then
        ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) k.toNat).obj (Opposite.op T) : Type)
      else PUnit) = PUnit) ∧
    (∀ (p q : ℕ) (hpq : p + q = 2 * N),
      ∃ hT2 : T2Space X, ∃ hCompact : CompactSpace X,
      ∃ hRealCharts : ChartedSpace (Fin (2 * N) → ℝ) X,
      ∃ o : TauCeti.HomologicalOrientation X (Fin (2 * N) → ℝ) (2 * N),
      ∃ cY : Homology ℤ T (2 * N),
        (∀ (y : X) (φ : OpenPartialHomeomorph X (Fin N → ℂ)),
          φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin N → ℂ) ω X →
          ∀ hy : y ∈ φ.source,
            (relativeHomologyProjection ℤ (pointComplementPair y) (2 * N)).hom cY =
              chartLocalClass N φ y hy) ∧
        letI := hT2
        letI := hCompact
        letI := hRealCharts
        let e : ∀ j : ℕ,
            (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
              (ModuleCat.of ℂ ℂ) j).obj (Opposite.op T) ≃ₗ[ℂ] Cohomology ℂ T j :=
          fun j =>
            ((Iso.refl _).trans
              ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) j).mapIso
                (Classical.choose (betti_hc_cochain_comparison ℂ) T))).toLinearEquiv
        let cup : ∀ {a b : ℕ},
            (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) a).obj
                (Opposite.op T) →
              (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) b).obj
                (Opposite.op T) →
              (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (a + b)).obj
                (Opposite.op T) :=
          fun {a b} α β => T.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
            (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
            (P := ModuleCat.of ℂ ℂ) (MonoidalCategory.leftUnitor _).inv
            (MonoidalCategory.leftUnitor _).hom a b (a + b) rfl α β
        let cZ : Homology ℤ T (2 * N) :=
          (TauCeti.uliftIntHomologyIso T (2 * N)).hom
            (o.fundamentalClass (Module.finrank_fin_fun ℝ))
        let cC : Homology ℂ T (2 * N) :=
          (generalChainCoefficientChange.1 (Int.castRingHom ℂ)).2.2.2.1 T (2 * N) cZ
        (cZ = cY) ∧
        ((∀ α : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
              (ModuleCat.of ℂ ℂ) p).obj (Opposite.op T),
            α ≠ 0 → ∃ β : (TauCeti.singularCohomologyFunctor
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q).obj (Opposite.op T),
              cohomologyEquivDualHomology ℂ T (p + q)
                (e (p + q) (cup α β))
                (hpq.symm ▸ cC) ≠ 0) ∧
          ∀ β : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
              (ModuleCat.of ℂ ℂ) q).obj (Opposite.op T),
            β ≠ 0 → ∃ α : (TauCeti.singularCohomologyFunctor
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) p).obj (Opposite.op T),
              cohomologyEquivDualHomology ℂ T (p + q)
                (e (p + q) (cup α β))
                (hpq.symm ▸ cC) ≠ 0)) := by
  classical
  let X := AlgebraicGeometry.ComplexPoint Y
  let T := TopCat.of X
  have hgeo := analytic_manifold_orientation_fundamental_class N Y
  haveI : CompactSpace X := hgeo.1.1
  haveI : T2Space X := hgeo.1.2.2.1
  haveI := AlgebraicGeometry.SmoothOfRelativeDimension.smooth N Y.hom
  have hfin : ∀ k : ℕ, FiniteDimensional ℂ (Homology ℂ T k) := by
    intro k
    haveI : IsManifold 𝓘(ℝ, Fin N → ℂ) ∞ X :=
      IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, Fin N → ℂ) ∞ X)
    haveI := TauCeti.FiniteCWType.of_isManifold X 𝓘(ℝ, Fin N → ℂ)
    exact TauCeti.finite_singularHomology_of_finiteCWType X (ModuleCat.of ℂ ℂ) k
  refine ⟨hgeo, ?_, ?_, ?_, ?_⟩
  · intro k
    haveI := hfin k
    exact LinearEquiv.finiteDimensional
      ((((Iso.refl _).trans
        ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) k).mapIso
          (Classical.choose (betti_hc_cochain_comparison ℂ) T))).toLinearEquiv).trans
        (cohomologyEquivDualHomology ℂ T k)).symm
  · intro k hk
    have hn : Module.finrank ℝ (Fin N → ℂ) = 2 * N := by
      rw [Module.finrank_pi_fintype]
      simp [Complex.finrank_real_complex, mul_comm]
    haveI : Subsingleton (Homology ℂ T k) :=
      ModuleCat.subsingleton_of_isZero
        (TauCeti.isZero_singularHomology_of_compactSpace
          (M := X) (E := Fin N → ℂ) (ModuleCat.of ℂ ℂ) hn hk)
    exact ((((Iso.refl _).trans
      ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) k).mapIso
        (Classical.choose (betti_hc_cochain_comparison ℂ) T))).toLinearEquiv).trans
      (cohomologyEquivDualHomology ℂ T k)).injective.subsingleton
  · intro k hk
    simp [show ¬ 0 ≤ k from not_le_of_gt hk]
  · intro p q hpq
    obtain ⟨hRealCharts, o, ho⟩ := complexChartTauOrientation N X
    letI := hRealCharts
    let z := o.fundamentalClass (Module.finrank_fin_fun ℝ)
    let cZ := (TauCeti.uliftIntHomologyIso T (2 * N)).hom z
    refine ⟨inferInstance, inferInstance, hRealCharts, o, cZ, ho, rfl, ?_⟩
    obtain ⟨d, _hdCanonical, _hcup, hd⟩ := nativeIntegralCupEvaluationComparison ℂ T
    have hnd := poincare_cup_product_nondegenerate o (Module.finrank_fin_fun ℝ) ℂ p q hpq
    constructor
    · intro α hα
      have hα' : d p α ≠ 0 := fun h =>
        hα ((d p).injective (h.trans (d p).map_zero.symm))
      obtain ⟨β, hβ⟩ := hnd.1 (d p α) hα'
      dsimp only at hβ
      erw [TauCeti.HomologicalOrientation.evalFundamentalClass_apply,
        TauCeti.HomologicalOrientation.mapFundamentalClass_id] at hβ
      refine ⟨(d q).symm β, ?_⟩
      rw [hd p q (2 * N) hpq α ((d q).symm β) z]
      simpa only [AddEquiv.apply_symm_apply] using hβ
    · intro β hβ
      have hβ' : d q β ≠ 0 := fun h =>
        hβ ((d q).injective (h.trans (d q).map_zero.symm))
      obtain ⟨α, hα⟩ := hnd.2 (d q β) hβ'
      dsimp only at hα
      erw [TauCeti.HomologicalOrientation.evalFundamentalClass_apply,
        TauCeti.HomologicalOrientation.mapFundamentalClass_id] at hα
      refine ⟨(d p).symm α, ?_⟩
      rw [hd p q (2 * N) hpq ((d p).symm α) β z]
      simpa only [AddEquiv.apply_symm_apply] using hα

end HodgeAtoms
