module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.e0c33bf04f640f53f2ffa6dc
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.de_rham_normalization.complex_coefficient_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Metric
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.complex_form_bundle.underlying_real_tangent
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.smooth_forms_of_type_pq_public.smoothKFormsToSmoothFormEquiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.harmonic_forms_public.smoothHermitianHodgeData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_riemann_primitive_11.harmonic_pointwise_primitive
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_riemann_primitive_11.primitive_integral_negative
public import TauCeti.Geometry.Manifold.Complex.Orientation

public section

open CategoryTheory AlgebraicTopology.Singular AlgebraicGeometry TauCeti ContinuousAlternatingMap
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Conversion step: the vanishing of the singular primitivity pairing gives the vanishing
of the integral of `σ0^(N-1) ∧ α`, and the singular conclusion pairing equals the integral of
`σ0^(N-2) ∧ α ∧ α` divided by the positive power of the integer multiple. -/
@[blueprint "HodgeAtoms.hodgeRiemannPrimitive11_stage2"]
theorem hodgeRiemannPrimitive11_stage2
    (N : ℕ) (hN : 2 ≤ N)
    (Y : AlgebraicGeometry.SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension N Y.structureMap]
    (hProjective : IsGrothendieckProjective Y.structureMap)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : HodgeAtoms.IsAmple Y.scheme A)
    (c : (TopCat.of (AlgebraicGeometry.ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 2 →
      (TopCat.of (AlgebraicGeometry.ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2)
    (omegaR : (TopCat.of (AlgebraicGeometry.ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 2)
    (fundamentalC : ↑(Homology ℂ (TopCat.of (AlgebraicGeometry.ComplexPoint Y.over)) (2 * N)))
    (cupC : ∀ {a b : ℕ},
      (TopCat.of (AlgebraicGeometry.ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) a →
        (TopCat.of (AlgebraicGeometry.ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) b →
        (TopCat.of (AlgebraicGeometry.ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (a + b))
    (omegaPower : ∀ a : ℕ,
      (TopCat.of (AlgebraicGeometry.ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * a))
    [SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y.over)]
    [ConnectedSpace (AlgebraicGeometry.ComplexPoint Y.over)]
    [IsManifold 𝓘(ℝ, Fin N → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y.over)]
    (h : (TopCat.of (AlgebraicGeometry.ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 2) :
    let oPrim : TauCeti.Manifold.Orientation 𝓘(ℝ, Fin N → ℂ)
        (AlgebraicGeometry.ComplexPoint Y.over) (Fin (2 * (N - 1) + 2)) :=
      (TauCeti.complexManifoldOrientation (Fin N → ℂ) (AlgebraicGeometry.ComplexPoint Y.over)).reindex
        (finCongr (by simp only [Module.finrank_fin_fun]; omega))
    let oConcl : TauCeti.Manifold.Orientation 𝓘(ℝ, Fin N → ℂ)
        (AlgebraicGeometry.ComplexPoint Y.over) (Fin (2 * (N - 2) + (2 + 2))) :=
      (TauCeti.complexManifoldOrientation (Fin N → ℂ) (AlgebraicGeometry.ComplexPoint Y.over)).reindex
        (finCongr (by simp only [Module.finrank_fin_fun]; omega))
    ∀ (σ0 : TauCeti.SmoothTwoForm 𝓘(ℝ, Fin N → ℂ) (AlgebraicGeometry.ComplexPoint Y.over))
      (hσ0 : σ0.IsKahler
        (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin N → ℂ)
          (AlgebraicGeometry.ComplexPoint Y.over)))
      (m : ℤ)
      (α : (HodgeAtoms.closedForms (Fin N → ℂ)
          (AlgebraicGeometry.ComplexPoint Y.over)).1 (1 + 1)),
        HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := Fin N → ℂ)
            (AlgebraicGeometry.ComplexPoint Y.over) (1 + 1) α.1 ∈
          (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold
            (Fin N → ℂ) (AlgebraicGeometry.ComplexPoint Y.over)).typeForms (F := ℂ) 1 1 →
        (∀ (y : AlgebraicGeometry.ComplexPoint Y.over)
          (u : Fin (1 + 1) → TangentSpace 𝓘(ℝ, Fin N → ℂ) y),
          (α.1.1 y u).im = 0) →
        α.1 ∈ (HodgeAtoms.smoothHermitianHodgeData hσ0.compatible.metric
          (fun x v w => by
            convert hσ0.compatible.metric_inner_apply_apply x v w using 3 <;>
              exact (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply
                (E := Fin N → ℂ) x _).symm)).2.2.1 (1 + 1) →
        (HodgeAtoms.deRhamClass (E := Fin N → ℂ)
          (AlgebraicGeometry.ComplexPoint Y.over)).1 (1 + 1) α = c h →
        α ≠ 0 →
        (((m : ℂ) ^ (N - 1) *
          ((TopCat.of (AlgebraicGeometry.ComplexPoint Y.over)).singularKronecker ℂ (2 * N)
            (show (TopCat.of (AlgebraicGeometry.ComplexPoint Y.over)).singularCohomology
                (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * N) from by
              have hd : 2 * (N - 1) + 2 = 2 * N := by omega
              rw [← hd]
              exact cupC (omegaPower (N - 1)) (c h))).hom fundamentalC =
            ((TauCeti.integralTopForm oPrim (fun y =>
              pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
                (ContinuousLinearMap.mul ℝ ℝ).continuous₂
                (ContinuousAlternatingMap.wedgePow (σ0.1 y) (N - 1))
                (Complex.reCLM.compContinuousAlternatingMap
                  ((HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := Fin N → ℂ)
                    (AlgebraicGeometry.ComplexPoint Y.over) (1 + 1) α.1).1 y))) : ℝ) : ℂ)) ∧
        ((m : ℂ) ^ (N - 2) *
          ((TopCat.of (AlgebraicGeometry.ComplexPoint Y.over)).singularKronecker ℂ (2 * N)
            (show (TopCat.of (AlgebraicGeometry.ComplexPoint Y.over)).singularCohomology
                (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * N) from by
              have hd : 2 * (N - 2) + (2 + 2) = 2 * N := by omega
              rw [← hd]
              exact cupC (omegaPower (N - 2))
                (cupC (c h) (c h)))).hom fundamentalC =
            ((TauCeti.integralTopForm oConcl (fun y =>
              pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
                (ContinuousLinearMap.mul ℝ ℝ).continuous₂
                (ContinuousAlternatingMap.wedgePow (σ0.1 y) (N - 2))
                (pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
                  (ContinuousLinearMap.mul ℝ ℝ).continuous₂
                  (Complex.reCLM.compContinuousAlternatingMap
                    ((HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := Fin N → ℂ)
                      (AlgebraicGeometry.ComplexPoint Y.over) (1 + 1) α.1).1 y))
                  (Complex.reCLM.compContinuousAlternatingMap
                    ((HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := Fin N → ℂ)
                      (AlgebraicGeometry.ComplexPoint Y.over) (1 + 1) α.1).1 y)))) : ℝ) : ℂ))) →
        ((TopCat.of (AlgebraicGeometry.ComplexPoint Y.over)).singularKronecker ℂ (2 * N)
          (show (TopCat.of (AlgebraicGeometry.ComplexPoint Y.over)).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * N) from by
            have hd : 2 * (N - 1) + 2 = 2 * N := by omega
            rw [← hd]
            exact cupC (omegaPower (N - 1)) (c h))).hom fundamentalC = 0 →
        0 < (m : ℝ) →
        Complex.re (((TopCat.of (AlgebraicGeometry.ComplexPoint Y.over)).singularKronecker ℂ (2 * N)
          (show (TopCat.of (AlgebraicGeometry.ComplexPoint Y.over)).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * N) from by
            have hd : 2 * (N - 2) + (2 + 2) = 2 * N := by omega
            rw [← hd]
            exact cupC (omegaPower (N - 2))
              (cupC (c h) (c h)))).hom fundamentalC) < 0  := by
  intro oPrim oConcl σ0 hσ0 m α hαtype hαreal hαharm hαclass hαne hC1 hPrimSing hmpos
  obtain ⟨hprimEq, hconclEq⟩ := hC1
  have hprimInt0 : TauCeti.integralTopForm oPrim
        (fun y => pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
          (ContinuousLinearMap.mul ℝ ℝ).continuous₂
          (ContinuousAlternatingMap.wedgePow (σ0.1 y) (N - 1))
          (Complex.reCLM.compContinuousAlternatingMap
            ((HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := Fin N → ℂ)
              (AlgebraicGeometry.ComplexPoint Y.over) (1 + 1) α.1).1 y))) = 0 := by
    have h0 : ((TauCeti.integralTopForm oPrim (fun y =>
        pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
          (ContinuousLinearMap.mul ℝ ℝ).continuous₂
          (ContinuousAlternatingMap.wedgePow (σ0.1 y) (N - 1))
          (Complex.reCLM.compContinuousAlternatingMap
            ((HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := Fin N → ℂ)
              (AlgebraicGeometry.ComplexPoint Y.over) (1 + 1) α.1).1 y))) : ℝ) : ℂ) = 0 := by
      rw [← hprimEq, hPrimSing]; simp
    exact_mod_cast h0
  have hn : Module.finrank ℂ (Fin N → ℂ) = N := by
    exact Module.finrank_fin_fun ℂ
  have hpoint := HodgeAtoms.hodgeRiemannPrimitive11_harmonic_pointwise_primitive
    N hn σ0 hσ0 α hαharm hαreal oPrim hprimInt0
  have hneg := HodgeAtoms.hodgeRiemannPrimitive11_primitive_integral_negative
    N hn hN σ0 hσ0 α hαtype hαreal hpoint hαne
  have hmk : (0 : ℝ) < (m : ℝ) ^ (N - 2) := pow_pos hmpos _
  have hre : (m : ℝ) ^ (N - 2) *
        Complex.re (((TopCat.of (AlgebraicGeometry.ComplexPoint Y.over)).singularKronecker ℂ (2 * N)
          (show (TopCat.of (AlgebraicGeometry.ComplexPoint Y.over)).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * N) from by
            have hd : 2 * (N - 2) + (2 + 2) = 2 * N := by omega
            rw [← hd]
            exact cupC (omegaPower (N - 2))
              (cupC (c h) (c h)))).hom fundamentalC) =
        TauCeti.integralTopForm oConcl
          (fun y => pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
            (ContinuousLinearMap.mul ℝ ℝ).continuous₂
            (ContinuousAlternatingMap.wedgePow (σ0.1 y) (N - 2))
            (pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
              (ContinuousLinearMap.mul ℝ ℝ).continuous₂
              (Complex.reCLM.compContinuousAlternatingMap
                ((HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := Fin N → ℂ)
                  (AlgebraicGeometry.ComplexPoint Y.over) (1 + 1) α.1).1 y))
              (Complex.reCLM.compContinuousAlternatingMap
                ((HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := Fin N → ℂ)
                  (AlgebraicGeometry.ComplexPoint Y.over) (1 + 1) α.1).1 y)))) := by
    have hr := congrArg Complex.re hconclEq
    have hcast : (m : ℂ) ^ (N - 2) = (((m : ℝ) ^ (N - 2) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast] at hr
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hr
    exact hr
  rcases mul_neg_iff.mp (lt_of_eq_of_lt hre hneg) with hlt | hgt
  · exact hlt.2
  · exact (not_lt_of_ge hmk.le hgt.1).elim

end HodgeAtoms
