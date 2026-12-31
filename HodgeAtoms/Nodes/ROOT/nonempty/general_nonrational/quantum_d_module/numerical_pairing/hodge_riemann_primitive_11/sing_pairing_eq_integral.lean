module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.e0c33bf04f640f53f2ffa6dc
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_classChild1.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.complexified_de_rham_wedge_power_comparison_smul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.kahler_de_rham_hard_lefschetz.complexified_de_rham_wedge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.kahler_de_rham_hard_lefschetz.complexified_de_rham_wedge_power.api
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.integration_comparison_multiplicative.comparison_wedge_cup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_riemann_primitive_11.general_period_eq_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.holomorphic_divisor_transverse_cap.fundamental_sign_model
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.smooth_forms_of_type_pq_public.smoothKFormsToSmoothFormEquiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.chartLocalClass.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_riemann_primitive_11.sing_real_forms
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_riemann_primitive_11.sing_wedge_power
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_riemann_primitive_11.sing_sign_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_riemann_primitive_11.sing_clause
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_riemann_primitive_11.sing_clause_assembly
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
public import TauCeti.Geometry.Manifold.Complex.Orientation

public section

open CategoryTheory AlgebraicTopology.Singular AlgebraicGeometry TauCeti ContinuousAlternatingMap
open scoped Manifold ContDiff

namespace HodgeAtoms



/-- The singular Kronecker pairings of cup powers of the polarization class against the
fundamental class equal, up to the power of the integer multiple, the integrals over the
complex points of the corresponding wedge powers of the representing Kähler form against the
real closed `(1,1)`-form. -/
@[blueprint "HodgeAtoms.hodgeRiemannPrimitive11_singPairingEqIntegral"]
theorem hodgeRiemannPrimitive11_singPairingEqIntegral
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
    (hcup : ∀ {a b : ℕ}
      (u : (TopCat.of (AlgebraicGeometry.ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) a)
      (v : (TopCat.of (AlgebraicGeometry.ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) b),
      cupC u v = (TopCat.of (AlgebraicGeometry.ComplexPoint Y.over)).singularCup ℂ
        (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
        (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom a b (a + b) rfl u v)
    (hfund : fundamentalC = HodgeAtoms.integralToComplexHomology
      (AlgebraicGeometry.ComplexPoint Y.over) (2 * N)
      (Classical.choose (ExistsUnique.exists
        (HodgeAtoms.integral_complex_fundamental_class N Y.over))))
    (hωpow : omegaPower = (HodgeAtoms.singularCohomologyCupPower
      (TopCat.of (AlgebraicGeometry.ComplexPoint Y.over)) (c omegaR)).1)
    [SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y.over)]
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
      (m : ℤ) (η : (HodgeAtoms.closedForms (Fin N → ℂ)
        (AlgebraicGeometry.ComplexPoint Y.over)).1 2),
      (η.1 : ∀ x : AlgebraicGeometry.ComplexPoint Y.over,
          TangentSpace 𝓘(ℝ, Fin N → ℂ) x [⋀^Fin 2]→L[ℝ] ℂ) =
        (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM σ0).1 →
      (HodgeAtoms.deRhamClass (E := Fin N → ℂ)
        (AlgebraicGeometry.ComplexPoint Y.over)).1 2 η = (m : ℂ) • c omegaR →
      ∀ (α : (HodgeAtoms.closedForms (Fin N → ℂ)
          (AlgebraicGeometry.ComplexPoint Y.over)).1 (1 + 1)),
        (∀ (y : AlgebraicGeometry.ComplexPoint Y.over)
          (u : Fin (1 + 1) → TangentSpace 𝓘(ℝ, Fin N → ℂ) y),
          (α.1.1 y u).im = 0) →
        (HodgeAtoms.deRhamClass (E := Fin N → ℂ)
          (AlgebraicGeometry.ComplexPoint Y.over)).1 (1 + 1) α = c h →
        ((m : ℂ) ^ (N - 1) *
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
                    (AlgebraicGeometry.ComplexPoint Y.over) (1 + 1) α.1).1 y)))) : ℝ) : ℂ)) := by
  intro oPrim oConcl σ0 hσ0 m η hηform hηclass α hαreal hαclass
  let X := AlgebraicGeometry.ComplexPoint Y.over
  let T := TopCat.of X
  let H : ℕ → Type := fun k =>
    T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k
  have hd1 : 2 * (N - 1) + 2 = 2 * N := by omega
  have hd2 : 2 * (N - 2) + (2 + 2) = 2 * N := by omega
  have hσ0c : σ0 ∈ TauCeti.closedForms 𝓘(ℝ, Fin N → ℂ) X 2 := hσ0.isClosed.mem_closedForms
  let a : TauCeti.deRhamCohomology 𝓘(ℝ, Fin N → ℂ) X 2 :=
    TauCeti.deRhamCohomology.mk _ 2 ⟨σ0, hσ0c⟩
  let b : TauCeti.complexDeRhamCohomology 𝓘(ℝ, Fin N → ℂ) X 2 :=
    TauCeti.complexDeRhamCohomology.mk _ 2 ⟨α.1, α.2⟩
  have hηeq : η = TauCeti.closedForms.ofReal 𝓘(ℝ, Fin N → ℂ) ⟨σ0, hσ0c⟩ := by
    apply Subtype.ext
    rw [TauCeti.closedForms.coe_ofReal]
    apply Subtype.ext
    exact hηform
  have hm1 : HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, Fin N → ℂ) X 2
      (TauCeti.complexDeRhamCohomology.ofReal _ 2 a) = (m : ℂ) • c omegaR := by
    have h1 : (HodgeAtoms.deRhamClass (E := Fin N → ℂ) X).1 2 η =
        HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, Fin N → ℂ) X 2
          (TauCeti.complexDeRhamCohomology.mk _ 2 η) := by
      rw [HodgeAtoms.deRhamClass_fst_eq_deRhamClassMap, HodgeAtoms.deRhamClassMap_eq]
      rfl
    rw [h1, hηeq, ← TauCeti.complexDeRhamCohomology.ofReal_mk] at hηclass
    exact hηclass
  have hb : HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, Fin N → ℂ) X (1 + 1) b = c h := by
    have h1 := hαclass
    rw [HodgeAtoms.deRhamClass_fst_eq_deRhamClassMap, HodgeAtoms.deRhamClassMap_eq] at h1
    exact h1
  -- The real part of `α`, as a smooth real form, and its closedness.
  let reαform : TauCeti.SmoothForm 𝓘(ℝ, Fin N → ℂ) X ℝ (1 + 1) :=
    TauCeti.SmoothForm.mapCoeff Complex.reCLM α.1
  have hreαclosed : reαform ∈ TauCeti.closedForms 𝓘(ℝ, Fin N → ℂ) X (1 + 1) := by
    have h2 := (TauCeti.complexClosedForms.re 𝓘(ℝ, Fin N → ℂ) ⟨α.1, α.2⟩).2
    rw [TauCeti.complexClosedForms.coe_re] at h2
    exact h2
  let bR : TauCeti.deRhamCohomology 𝓘(ℝ, Fin N → ℂ) X 2 :=
    TauCeti.deRhamCohomology.mk _ 2 ⟨reαform, hreαclosed⟩
  have hbR : b = TauCeti.complexDeRhamCohomology.ofReal 𝓘(ℝ, Fin N → ℂ) 2 bR := by
    have hrep' := HodgeAtoms.complexDeRhamCohomology_mk_eq_ofReal_re (I := 𝓘(ℝ, Fin N → ℂ)) (M := X)
      ⟨α.1, α.2⟩ (fun y v => hαreal y v)
    refine hrep'.trans (congrArg _ (congrArg _ (Subtype.ext ?_)))
    rw [TauCeti.complexClosedForms.coe_re]
  have hrep1 := complexifiedDeRhamWedgePower_ofReal_mk (I := 𝓘(ℝ, Fin N → ℂ)) (M := X)
    ⟨σ0, hσ0c⟩ (N - 1) ⟨reαform, hreαclosed⟩
  have hrep2 := complexifiedDeRhamWedgePower_ofReal_mk (I := 𝓘(ℝ, Fin N → ℂ)) (M := X)
    ⟨σ0, hσ0c⟩ (N - 2) ⟨TauCeti.SmoothForm.wedge reαform reαform,
      TauCeti.SmoothForm.wedge_mem_closedForms hreαclosed hreαclosed⟩
  -- The real top forms for the two conjuncts.
  let η1 : TauCeti.closedForms 𝓘(ℝ, Fin N → ℂ) X (2 * (N - 1) + 2) :=
    ⟨TauCeti.SmoothForm.wedge (σ0.wedgePow (N - 1)) reαform,
      TauCeti.SmoothForm.wedge_mem_closedForms
        (TauCeti.SmoothForm.wedgePow_mem_closedForms hσ0c (N - 1)) hreαclosed⟩
  let η2 : TauCeti.closedForms 𝓘(ℝ, Fin N → ℂ) X (2 * (N - 2) + (2 + 2)) :=
    ⟨TauCeti.SmoothForm.wedge (σ0.wedgePow (N - 2))
        (TauCeti.SmoothForm.wedge reαform reαform),
      TauCeti.SmoothForm.wedge_mem_closedForms
        (TauCeti.SmoothForm.wedgePow_mem_closedForms hσ0c (N - 2))
        (TauCeti.SmoothForm.wedge_mem_closedForms hreαclosed hreαclosed)⟩
  have hη1val : (η1.1 : TauCeti.RoughForm 𝓘(ℝ, Fin N → ℂ) X ℝ (2 * (N - 1) + 2)) =
      (fun y => pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (ContinuousAlternatingMap.wedgePow (σ0.1 y) (N - 1))
        (Complex.reCLM.compContinuousAlternatingMap
          ((HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := Fin N → ℂ)
            X (1 + 1) α.1).1 y))) := by
    funext y
    ext v
    show (TauCeti.SmoothForm.wedge (σ0.wedgePow (N - 1)) reαform).1 y v = _
    rw [TauCeti.SmoothForm.wedge_def, TauCeti.SmoothForm.coe_wedgeWith,
      TauCeti.RoughForm.wedgeWith_apply, ContinuousAlternatingMap.pairedWedge_apply,
      TauCeti.SmoothForm.wedgePow_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro σ _
    congr 1
    show (ContinuousLinearMap.mul ℝ ℝ) ((σ0.1 y).wedgePow (N - 1) _) (reαform.1 y _) = _
    rw [show reαform = TauCeti.SmoothForm.mapCoeff Complex.reCLM α.1 from rfl,
      TauCeti.SmoothForm.coe_mapCoeff Complex.reCLM α.1, TauCeti.RoughForm.mapCoeff_apply]
    congr 1
  have hη2val : (η2.1 : TauCeti.RoughForm 𝓘(ℝ, Fin N → ℂ) X ℝ (2 * (N - 2) + (2 + 2))) =
      (fun y => pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (ContinuousAlternatingMap.wedgePow (σ0.1 y) (N - 2))
        (pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
          (ContinuousLinearMap.mul ℝ ℝ).continuous₂
          (Complex.reCLM.compContinuousAlternatingMap
            ((HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := Fin N → ℂ)
              X (1 + 1) α.1).1 y))
          (Complex.reCLM.compContinuousAlternatingMap
            ((HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := Fin N → ℂ)
              X (1 + 1) α.1).1 y)))) := by
    have hval2 : ∀ y : X, (η2.1.1 y) =
        pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
          (ContinuousAlternatingMap.wedgePow (σ0.1 y) (N - 2))
          (pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
            (Complex.reCLM.compContinuousAlternatingMap (α.1.1 y))
            (Complex.reCLM.compContinuousAlternatingMap (α.1.1 y))) := by
      intro y
      ext v
      show (TauCeti.SmoothForm.wedge (σ0.wedgePow (N - 2))
        (TauCeti.SmoothForm.wedge reαform reαform)).1 y v = _
      rw [TauCeti.SmoothForm.wedge_def, TauCeti.SmoothForm.coe_wedgeWith,
        TauCeti.RoughForm.wedgeWith_apply, ContinuousAlternatingMap.pairedWedge_apply,
        TauCeti.SmoothForm.wedgePow_apply, TauCeti.SmoothForm.wedge_def,
        TauCeti.SmoothForm.coe_wedgeWith]
      congr 2
      funext σ
      congr 1
      rw [TauCeti.RoughForm.wedgeWith_apply, ContinuousAlternatingMap.pairedWedge_apply]
      congr 1
      congr 1
      apply Finset.sum_congr rfl
      intro τ _
      rw [show reαform = TauCeti.SmoothForm.mapCoeff Complex.reCLM α.1 from rfl,
        TauCeti.SmoothForm.coe_mapCoeff Complex.reCLM α.1, TauCeti.RoughForm.mapCoeff_apply,
        TauCeti.RoughForm.mapCoeff_apply]
      rfl
    funext y
    rw [hval2 y]
    congr 2
  -- The integral fundamental class and its sign comparison.
  haveI : IsManifold 𝓘(ℂ, Fin N → ℂ) 1 X :=
    IsManifold.of_le (m := 1) (n := ω) (by simp)
  haveI : IsManifold 𝓘(ℝ, Fin N → ℂ) 1 X :=
    IsManifold.of_le (m := 1) (n := ∞) (by norm_num)
  let cZ : AlgebraicTopology.Singular.Homology ℤ (TopCat.of X) (2 * N) :=
    Classical.choose (ExistsUnique.exists (HodgeAtoms.integral_complex_fundamental_class N Y.over))
  have hcZ : ∀ (x : X) (φ : OpenPartialHomeomorph X (Fin N → ℂ)),
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin N → ℂ) ω X → ∀ hx : x ∈ φ.source,
        (AlgebraicTopology.Singular.relativeHomologyProjection ℤ
          (AlgebraicTopology.Singular.pointComplementPair x) (2 * N)).hom cZ =
          HodgeAtoms.chartLocalClass N φ x hx :=
    Classical.choose_spec (ExistsUnique.exists
      (HodgeAtoms.integral_complex_fundamental_class N Y.over))
  have hZ1 := HodgeAtoms.uliftInt_fundamentalClass_complexManifoldOrientation_cast_eq_sign_smul
    (M := X) (N := N) (n := 2 * (N - 1) + 1) (by omega) hd1 cZ hcZ
    (by simp only [Module.finrank_fin_fun]; omega)
    (by simp only [Module.finrank_pi_fintype, Complex.finrank_real_complex, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]; omega)
  have hZ2 := HodgeAtoms.uliftInt_fundamentalClass_complexManifoldOrientation_cast_eq_sign_smul
    (M := X) (N := N) (n := 2 * (N - 2) + 3) (by omega) hd2 cZ hcZ
    (by simp only [Module.finrank_fin_fun]; omega)
    (by simp only [Module.finrank_pi_fintype, Complex.finrank_real_complex, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]; omega)
  have hclause1 := HodgeAtoms.kronecker_complexDeRhamComparison_cast_ofReal_mk_eq_ofReal_integralTopForm
    (E := Fin N → ℂ) (M := X) (n := 2 * (N - 1) + 1) (t := 2 * N) hd1
    (by simp only [Module.finrank_pi_fintype, Complex.finrank_real_complex, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]; omega)
    oPrim η1 cZ fundamentalC hfund hZ1
  have hclause2 := HodgeAtoms.kronecker_complexDeRhamComparison_cast_ofReal_mk_eq_ofReal_integralTopForm
    (E := Fin N → ℂ) (M := X) (n := 2 * (N - 2) + 3) (t := 2 * N) hd2
    (by simp only [Module.finrank_pi_fintype, Complex.finrank_real_complex, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]; omega)
    oConcl η2 cZ fundamentalC hfund hZ2
  have hwp1 : HodgeAtoms.complexifiedDeRhamWedgePower 2 2 a (N - 1) b =
      TauCeti.complexDeRhamCohomology.ofReal 𝓘(ℝ, Fin N → ℂ) (2 * (N - 1) + 2)
        (TauCeti.deRhamCohomology.mk 𝓘(ℝ, Fin N → ℂ) (2 * (N - 1) + 2) η1) := by
    rw [show a = TauCeti.deRhamCohomology.mk 𝓘(ℝ, Fin N → ℂ) 2 ⟨σ0, hσ0c⟩ from rfl, hbR]
    exact hrep1
  have hfin1 : (T.singularKronecker ℂ (2 * N)
        (HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, Fin N → ℂ) X (2 * N)
          (LinearEquiv.cast (R := ℂ)
            (M := TauCeti.complexDeRhamCohomology 𝓘(ℝ, Fin N → ℂ) X) hd1
            (HodgeAtoms.complexifiedDeRhamWedgePower 2 2 a (N - 1) b)))).hom fundamentalC =
      ((TauCeti.integralTopForm oPrim (fun y =>
          pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
            (ContinuousLinearMap.mul ℝ ℝ).continuous₂
            (ContinuousAlternatingMap.wedgePow (σ0.1 y) (N - 1))
            (Complex.reCLM.compContinuousAlternatingMap
              ((HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := Fin N → ℂ)
                X (1 + 1) α.1).1 y))) : ℝ) : ℂ) := by
    rw [hwp1, hclause1, hη1val]
  let b2 : TauCeti.complexDeRhamCohomology 𝓘(ℝ, Fin N → ℂ) X (2 + 2) :=
    TauCeti.complexDeRhamCohomology.mk _ (2 + 2)
      ⟨TauCeti.SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) α.1 α.1,
        HodgeAtoms.smoothForm_wedgeWith_mul_mem_complexClosedForms α.2 α.2⟩
  have hb2R : b2 = TauCeti.complexDeRhamCohomology.ofReal 𝓘(ℝ, Fin N → ℂ) (2 + 2)
      (TauCeti.deRhamCohomology.mk 𝓘(ℝ, Fin N → ℂ) (2 + 2)
        ⟨TauCeti.SmoothForm.wedge reαform reαform,
          TauCeti.SmoothForm.wedge_mem_closedForms hreαclosed hreαclosed⟩) := by
    have h4 := HodgeAtoms.complexDeRhamCohomology_mk_wedge_eq_ofReal_re_wedge
      (I := 𝓘(ℝ, Fin N → ℂ)) (M := X) ⟨α.1, α.2⟩ ⟨α.1, α.2⟩
      (fun y v => hαreal y v) (fun y v => hαreal y v)
    refine h4.trans (congrArg _ (congrArg _ (Subtype.ext ?_)))
    simp only [TauCeti.complexClosedForms.coe_re]
    rfl
  have hb2 : HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, Fin N → ℂ) X (2 + 2) b2 =
      cupC (c h) (c h) := by
    have h1 := HodgeAtoms.complexDeRhamCohomology_mk_wedgeWith_self_comparison_eq_cup (I := 𝓘(ℝ, Fin N → ℂ)) (M := X) ⟨α.1, α.2⟩
    have hb' : HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, Fin N → ℂ) X (1 + 1)
        (TauCeti.complexDeRhamCohomology.mk _ (1 + 1) ⟨α.1, α.2⟩) = c h := hb
    refine h1.trans ?_
    rw [hb', hcup]
  have hwp2 : HodgeAtoms.complexifiedDeRhamWedgePower 2 4 a (N - 2) b2 =
      TauCeti.complexDeRhamCohomology.ofReal 𝓘(ℝ, Fin N → ℂ) (2 * (N - 2) + (2 + 2))
        (TauCeti.deRhamCohomology.mk 𝓘(ℝ, Fin N → ℂ) (2 * (N - 2) + (2 + 2)) η2) := by
    rw [show a = TauCeti.deRhamCohomology.mk 𝓘(ℝ, Fin N → ℂ) 2 ⟨σ0, hσ0c⟩ from rfl, hb2R]
    exact hrep2
  have hfin2 : (T.singularKronecker ℂ (2 * N)
        (HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, Fin N → ℂ) X (2 * N)
          (LinearEquiv.cast (R := ℂ)
            (M := TauCeti.complexDeRhamCohomology 𝓘(ℝ, Fin N → ℂ) X) hd2
            (HodgeAtoms.complexifiedDeRhamWedgePower 2 4 a (N - 2) b2)))).hom fundamentalC =
      ((TauCeti.integralTopForm oConcl (fun y =>
          pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
            (ContinuousLinearMap.mul ℝ ℝ).continuous₂
            (ContinuousAlternatingMap.wedgePow (σ0.1 y) (N - 2))
            (pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
              (ContinuousLinearMap.mul ℝ ℝ).continuous₂
              (Complex.reCLM.compContinuousAlternatingMap
                ((HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := Fin N → ℂ)
                  X (1 + 1) α.1).1 y))
              (Complex.reCLM.compContinuousAlternatingMap
                ((HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := Fin N → ℂ)
                  X (1 + 1) α.1).1 y)))) : ℝ) : ℂ) := by
    rw [hwp2, hclause2, hη2val]
  constructor
  · -- first conjunct
    exact HodgeAtoms.singPairingEqIntegral_clause_assembly hd1 (m : ℂ) (c omegaR) a b (c h)
      fundamentalC cupC omegaPower hcup (congrFun hωpow (N - 1)) hm1 hb hfin1
  · -- second conjunct
    exact HodgeAtoms.singPairingEqIntegral_clause_assembly hd2 (m : ℂ) (c omegaR) a b2 (cupC (c h) (c h))
      fundamentalC cupC omegaPower hcup (congrFun hωpow (N - 2)) hm1 hb2 hfin2

end HodgeAtoms
