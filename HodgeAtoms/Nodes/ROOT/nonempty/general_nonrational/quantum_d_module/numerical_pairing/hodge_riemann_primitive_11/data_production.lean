module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.e0c33bf04f640f53f2ffa6dc
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Metric
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.complex_form_bundle.underlying_real_tangent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class_public.analytic_manifold_orientation_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.harmonic_forms_public.smoothHermitianHodgeData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.de_rham_normalization.complex_coefficient_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_betti_homology_finiteness
import HodgeAtoms.Nodes.«def».projective_variety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_riemann_primitive_11.hodgeRiemannPrimitive11_real_harmonic_representative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_riemann_primitive_11.complex_coefficient_image_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_riemann_primitive_11.ample_multiple_pos
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_riemann_primitive_11.real_complex_injective

public section

open CategoryTheory AlgebraicTopology.Singular AlgebraicGeometry TauCeti ContinuousAlternatingMap
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Data production step: for a real class `h` of type `(1,1)`, there are a positive integer
multiple `m`, a Kähler form `σ0` representing `m` times the complexified polarization class,
its closed representing form `η`, and a nonzero real harmonic `(1,1)` representative `α0` of
`h` for the metric of `σ0`. -/
@[blueprint "HodgeAtoms.hodgeRiemannPrimitive11_data_production"]
theorem hodgeRiemannPrimitive11_data_production
    (N : ℕ) (hN : 2 ≤ N)
    (Y : AlgebraicGeometry.SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension N Y.structureMap]
    (hProjective : IsGrothendieckProjective Y.structureMap)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : HodgeAtoms.IsAmple Y.scheme A)
    (EU : ∀ (k : Type) [CommRing k],
      (TopCat.of (AlgebraicGeometry.ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of k (ULift.{0} k)) k (ModuleCat.of k (ULift.{0} k)) 2 ≅
        (TopCat.of (AlgebraicGeometry.ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of k k) k (ModuleCat.of k k) 2)
    (c : (TopCat.of (AlgebraicGeometry.ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 2 →
      (TopCat.of (AlgebraicGeometry.ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2)
    (omegaR : (TopCat.of (AlgebraicGeometry.ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 2)
    (hEU : ∀ (k : Type) [CommRing k], EU k =
      (HomologicalComplex.homologyFunctor _ _ 2).mapIso
        (HodgeAtoms.singularCochainULiftIso k
          (TopCat.of (AlgebraicGeometry.ComplexPoint Y.over))).1)
    (hc : ∀ v, c v = (EU ℂ).hom
      ((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ)
        (TopCat.of (AlgebraicGeometry.ComplexPoint Y.over))).1.2 2 ((EU ℝ).inv v)))
    (homega : omegaR = (HodgeAtoms.cochainModelComparison ℝ
      (TopCat.of (AlgebraicGeometry.ComplexPoint Y.over)) 2).hom
      (HodgeAtoms.realPolarizationClass Y N hProjective A hA))
    [T2Space (AlgebraicGeometry.ComplexPoint Y.over)]
    [SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y.over)]
    [IsManifold 𝓘(ℝ, Fin N → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y.over)]
    (h : (TopCat.of (AlgebraicGeometry.ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 2)
    (hType : c h ∈ (HodgeAtoms.deRhamClass (E := Fin N → ℂ)
      (AlgebraicGeometry.ComplexPoint Y.over)).2 1 1)
    (hne : h ≠ 0) :
    ∃ (m : ℤ) (σ0 : TauCeti.SmoothTwoForm 𝓘(ℝ, Fin N → ℂ)
        (AlgebraicGeometry.ComplexPoint Y.over))
      (hσ0 : σ0.IsKahler
        (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin N → ℂ)
          (AlgebraicGeometry.ComplexPoint Y.over)))
      (η : (HodgeAtoms.closedForms (Fin N → ℂ)
        (AlgebraicGeometry.ComplexPoint Y.over)).1 2),
      (η.1 : ∀ x : AlgebraicGeometry.ComplexPoint Y.over,
          TangentSpace 𝓘(ℝ, Fin N → ℂ) x [⋀^Fin 2]→L[ℝ] ℂ) =
        (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM σ0).1 ∧
      (HodgeAtoms.deRhamClass (E := Fin N → ℂ)
        (AlgebraicGeometry.ComplexPoint Y.over)).1 2 η = (m : ℂ) • c omegaR ∧
      (∃ α : (HodgeAtoms.closedForms (Fin N → ℂ)
          (AlgebraicGeometry.ComplexPoint Y.over)).1 (1 + 1),
        HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := Fin N → ℂ)
            (AlgebraicGeometry.ComplexPoint Y.over) (1 + 1) α.1 ∈
          (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold
            (Fin N → ℂ) (AlgebraicGeometry.ComplexPoint Y.over)).typeForms (F := ℂ) 1 1 ∧
        (∀ (y : AlgebraicGeometry.ComplexPoint Y.over)
          (u : Fin (1 + 1) → TangentSpace 𝓘(ℝ, Fin N → ℂ) y),
          (α.1.1 y u).im = 0) ∧
        α.1 ∈ (HodgeAtoms.smoothHermitianHodgeData hσ0.compatible.metric
          (fun x v w => by
            convert hσ0.compatible.metric_inner_apply_apply x v w using 3 <;>
              exact (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply
                (E := Fin N → ℂ) x _).symm)).2.2.1 (1 + 1) ∧
        (HodgeAtoms.deRhamClass (E := Fin N → ℂ)
          (AlgebraicGeometry.ComplexPoint Y.over)).1 (1 + 1) α = c h ∧
        α ≠ 0) ∧
      0 < (m : ℝ) := by
  have hY : «def.projective_variety» Y.scheme Y.structureMap :=
    ⟨Y.isIntegral, Y.projective⟩
  obtain ⟨m, σ0, hσ0, hmne, η, hηform, hηclass⟩ :=
    HodgeAtoms.ample_class_kahler_representative Y.over N hN hY A hA
  have hfinite :=
    HodgeAtoms.finiteDimensional_singularHomology_smoothProjectiveComplexPoint Y.over
  have hc6 : ∀ v, c v =
      ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 2).mapIso
        (HodgeAtoms.singularCochainULiftIso ℂ
          (TopCat.of (AlgebraicGeometry.ComplexPoint Y.over))).1).hom
        ((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ)
          (TopCat.of (AlgebraicGeometry.ComplexPoint Y.over))).1.2 2
          (((HomologicalComplex.homologyFunctor (ModuleCat ℝ) (ComplexShape.up ℕ) 2).mapIso
            (HodgeAtoms.singularCochainULiftIso ℝ
              (TopCat.of (AlgebraicGeometry.ComplexPoint Y.over))).1).inv v)) := by
    intro v
    rw [hc v, hEU ℂ, hEU ℝ]
  have hCanonEq : ∀ v, (HodgeAtoms.singularCohomologyULiftEquiv ℂ
        (TopCat.of (AlgebraicGeometry.ComplexPoint Y.over)) 2)
        ((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ)
          (TopCat.of (AlgebraicGeometry.ComplexPoint Y.over))).1.2 2
          ((HodgeAtoms.singularCohomologyULiftEquiv ℝ
            (TopCat.of (AlgebraicGeometry.ComplexPoint Y.over)) 2).symm v)) = c v :=
    fun v => by
      rw [HodgeAtoms.singularCohomologyULiftEquiv.eq_def,
        HodgeAtoms.singularCohomologyULiftEquiv.eq_def]
      exact (hc6 v).symm
  have hTypeCanon : (HodgeAtoms.singularCohomologyULiftEquiv ℂ
        (TopCat.of (AlgebraicGeometry.ComplexPoint Y.over)) 2)
        ((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ)
          (TopCat.of (AlgebraicGeometry.ComplexPoint Y.over))).1.2 2
          ((HodgeAtoms.singularCohomologyULiftEquiv ℝ
            (TopCat.of (AlgebraicGeometry.ComplexPoint Y.over)) 2).symm h)) ∈
      (HodgeAtoms.deRhamClass (E := Fin N → ℂ)
        (AlgebraicGeometry.ComplexPoint Y.over)).2 1 1 := by
    rw [hCanonEq h]
    exact hType
  obtain ⟨α0, hαtype, hαreal, hαharm, hαclass⟩ :=
    HodgeAtoms.hodgeRiemannPrimitive11_real_harmonic_representative
      (E := Fin N → ℂ) (M := AlgebraicGeometry.ComplexPoint Y.over) σ0 hσ0 hfinite h
      hTypeCanon
  have hαclassC : (HodgeAtoms.deRhamClass (E := Fin N → ℂ)
        (AlgebraicGeometry.ComplexPoint Y.over)).1 (1 + 1) α0 = c h :=
    hαclass.trans (hCanonEq h)
  have hαne : α0 ≠ 0 := by
    intro h0
    apply hne
    refine HodgeAtoms.hodgeRiemannPrimitive11_realComplex_injective
      (TopCat.of (AlgebraicGeometry.ComplexPoint Y.over)) c hc6 h ?_
    rw [← hαclassC, h0]
    exact map_zero _
  have hCCI := HodgeAtoms.hodgeRiemannPrimitive11_complexCoefficientImage_eq
    N hN Y hProjective A hA
  have hCCI' : HodgeAtoms.complexCoefficientImage Y.over N A = c omegaR := by
    rw [hc omegaR, homega, hEU ℂ, hEU ℝ]
    exact hCCI
  have hηclass' : (HodgeAtoms.deRhamClass (E := Fin N → ℂ)
        (AlgebraicGeometry.ComplexPoint Y.over)).1 2 η = (m : ℂ) • c omegaR :=
    hηclass.trans (congrArg ((m : ℂ) • ·) hCCI')
  have hmpos : 0 < (m : ℝ) := by
    refine HodgeAtoms.hodgeRiemannPrimitive11_ampleMultiple_pos
      N hN Y hProjective A hA σ0 hσ0 m η hηform ?_
    rw [hηclass', hCanonEq, homega]
  exact ⟨m, σ0, hσ0, η, hηform, hηclass', ⟨α0, hαtype, hαreal, hαharm, hαclassC, hαne⟩, hmpos⟩

end HodgeAtoms
