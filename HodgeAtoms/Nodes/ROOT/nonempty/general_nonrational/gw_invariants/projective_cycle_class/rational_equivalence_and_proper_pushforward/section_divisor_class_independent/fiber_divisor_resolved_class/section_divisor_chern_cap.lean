module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.line_bundle_section_divisor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolved_cycle_candidate
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_core_is_holomorphic
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Basic
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.integral_first_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.section_divisor_chern_cap.prime_divisor_cap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.section_divisor_chern_cap.chern_class_factorization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolved_cycle_candidate.api
public import Mathlib.Data.Finsupp.Interval

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular MonoidalCategory
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- For a smooth connected projective complex variety `X` of dimension `k+1`, the native
Weil divisor of every nonzero section of an invertible sheaf is supported on finitely many
codimension-one points, with its full local orders as coefficients. For any finite enumeration
of exactly that support, any integral closed-subvariety carriers with those underlying prime
divisors, and any projective birational resolutions of dimension `k` with smooth connected
projective sources, the rational cycle obtained by pushing forward their complex-oriented
fundamental classes is the cap product of the rational image of the integral first Chern class
of the analytified sheaf with the complex-oriented fundamental class of `X(C)`. The support
enumeration is allowed to be empty. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.section_divisor_chern_cap"]
theorem section_divisor_chern_cap
    (k : ℕ) (X : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [SmoothOfRelativeDimension (k + 1) X.hom]
    [IsProjective X.hom] [ConnectedSpace X.left]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X.left)
    (s : Γ(L.obj, ⊤)) (hs : s ≠ 0) :
    let D := OfflineLineSectionDivisor.lineBundleSectionDivisor (d := k + 1) L.obj s hs
    (∀ E : TauCeti.AlgebraicGeometry.CodimensionOnePoint X.left,
      0 ≤ TauCeti.AlgebraicGeometry.WeilDivisor.coeff D E) ∧
    ∀ (m : ℕ) (E : Fin m → TauCeti.AlgebraicGeometry.CodimensionOnePoint X.left),
      (∀ E₀ : TauCeti.AlgebraicGeometry.CodimensionOnePoint X.left,
        TauCeti.AlgebraicGeometry.WeilDivisor.coeff D E₀ ≠ 0 ↔ ∃ j, E j = E₀) →
      Function.Injective E →
      ∀ (V : Fin m → Over (Spec (CommRingCat.of ℂ)))
        (i : ∀ j, V j ⟶ X)
        (hVIntegral : ∀ j, AlgebraicGeometry.IsIntegral (V j).left)
        (hVClosed : ∀ j, IsClosedImmersion (i j).left)
        (hVSupport : ∀ j, Set.range (i j).left = closure ({(E j : X.left)} : Set X.left))
        (hVDimension : ∀ j, topologicalKrullDim (V j).left = (k : WithBot ℕ∞))
        (Y : Fin m → Over (Spec (CommRingCat.of ℂ)))
        (r : ∀ j, Y j ⟶ V j)
        (hRProjective : ∀ j, IsProjective (r j).left)
        (hRBirational : ∀ j,
          AlgebraicGeometry.Scheme.BirationalOver (r j).left (𝟙 (V j).left))
        (hYIntegral : ∀ j, AlgebraicGeometry.IsIntegral (Y j).left)
        (hYSmooth : ∀ j, SmoothOfRelativeDimension k (Y j).hom)
        (hYProjective : ∀ j, IsProjective (Y j).hom)
        (hYConnected : ∀ j, ConnectedSpace (Y j).left),
        let a : Fin m → ℚ := fun j =>
          ((TauCeti.AlgebraicGeometry.WeilDivisor.coeff D (E j) : ℤ) : ℚ)
        let candidate := resolvedCycleCandidate X k m V i hVIntegral hVClosed
          hVDimension Y r hRProjective hRBirational hYIntegral hYSmooth hYProjective a
        let T := TopCat.of (ComplexPoint X)
        let orientation := analytic_manifold_orientation_fundamental_class (k + 1) X
        letI : T2Space (ComplexPoint X) := orientation.1.2.2.1
        letI : SecondCountableTopology (ComplexPoint X) := orientation.1.2.2.2.1
        letI : IsManifold 𝓘(ℂ, Fin (k + 1) → ℂ) ω (ComplexPoint X) :=
          orientation.1.2.2.2.2
        let fundamentalZ : Homology ℤ T (2 * (k + 1)) :=
          Classical.choose (ExistsUnique.exists orientation.2.2.2)
        let fundamentalQ : Homology ℚ T (2 * (k + 1)) :=
          (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1
            T (2 * (k + 1)) fundamentalZ
        let lineBundle := generalAnalyticLineBundle X L
        letI : lineBundle.IsContMDiff 𝓘(ℂ, Fin (k + 1) → ℂ) ω :=
          (algebraicLineBundleCore_isHolomorphic X L).1 (k + 1)
        let c₁ : Cohomology ℤ T 2 :=
          integralFirstChernClass (k + 1) (ComplexPoint X) lineBundle.Fiber
        let c₁Q :=
          (integralCoefficientMap T 2).hom
            ((cochainModelComparison ℤ T 2).hom c₁)
        let U := ModuleCat.of ℚ ℚ
        let cap := T.singularCap ℚ (λ_ U).inv (λ_ U).hom
          2 (2 * k) (2 * (k + 1)) (by omega)
        candidate = (cap c₁Q).hom fundamentalQ := by
  refine ⟨?_, ?_⟩
  · have h := OfflineLineSectionDivisor.lineBundleSectionDivisor_effective
      (d := k + 1) L.obj s hs
    exact TauCeti.AlgebraicGeometry.WeilDivisor.coeff_nonneg h
  · intro m E hSupp hInj V i hVIntegral hVClosed hVSupport hVDimension Y r hRProjective
      hRBirational hYIntegral hYSmooth hYProjective hYConnected
    obtain ⟨M, t, ht, hSelf, hOther, hc⟩ :=
      section_divisor_chern_cap_chern_class_factorization k X L s hs m E hSupp hInj
    intro a candidate T orientation fundamentalZ fundamentalQ lineBundle c₁ c₁Q U cap
    let _ : T2Space (ComplexPoint X) := orientation.1.2.2.1
    let _ : SecondCountableTopology (ComplexPoint X) := orientation.1.2.2.2.1
    let _ : IsManifold 𝓘(ℂ, Fin (k + 1) → ℂ) ω (ComplexPoint X) := orientation.1.2.2.2.2
    let c1 := fun j =>
      letI : (generalAnalyticLineBundle X (M j)).IsContMDiff 𝓘(ℂ, Fin (k + 1) → ℂ) ω :=
        (algebraicLineBundleCore_isHolomorphic X (M j)).1 (k + 1)
      (integralCoefficientMap T 2).hom
        ((cochainModelComparison ℤ T 2).hom
          (integralFirstChernClass (k + 1) (ComplexPoint X)
            (generalAnalyticLineBundle X (M j)).Fiber))
    have hA : ∀ j, resolvedCycleCandidate X k 1 (fun _ => V j) (fun _ => i j)
        (fun _ => hVIntegral j) (fun _ => hVClosed j) (fun _ => hVDimension j)
        (fun _ => Y j) (fun _ => r j) (fun _ => hRProjective j) (fun _ => hRBirational j)
        (fun _ => hYIntegral j) (fun _ => hYSmooth j) (fun _ => hYProjective j)
        (fun _ => 1) = (cap (c1 j)).hom fundamentalQ := fun j =>
      section_divisor_chern_cap_prime_divisor_cap k X (M j) (t j) (ht j) (E j) (hSelf j)
        (hOther j) (V j) (i j) (hVIntegral j) (hVClosed j) (hVSupport j) (hVDimension j)
        (Y j) (r j) (hRProjective j) (hRBirational j) (hYIntegral j) (hYSmooth j)
        (hYProjective j) (hYConnected j)
    have hc' : c₁Q = ∑ j, a j • c1 j := hc
    have hcand : candidate = ∑ j, a j • (cap (c1 j)).hom fundamentalQ := by
      simp only [candidate]
      rw [resolvedCycleCandidate_eq_sum_single]
      exact Finset.sum_congr rfl fun j _ => by rw [hA j]
    rw [hcand, hc']
    have hsum := map_sum cap (fun j => a j • c1 j) Finset.univ
    erw [hsum]
    simp only [ModuleCat.hom_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    erw [map_smul]
    simp only [ModuleCat.hom_smul, LinearMap.smul_apply]
    rfl

end HodgeAtoms

end
