module
public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.ComplexPoint.SmoothConnected
public import Mathlib.Algebra.Category.Grp.Abelian
public import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_positive.integral_value
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Metric
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points.zero_locus
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.smooth_forms_of_type_pq_public.smoothKFormsToSmoothFormEquiv
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient_public.cubicHypersurface_isProjective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four
public import HodgeAtoms.Nodes.«def».cubic_fourfold
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class_public.analytic_manifold_orientation_fundamental_class
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.integration_comparison_multiplicative.comparison_wedge_cup
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_wedge_vanishes.wedge_zero.de_rham_class_fst
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_classChild1.api
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.wedge_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.kahler_lefschetz_wedge_closed.kahler_lefschetz_wedge_closed_native_wedge
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.exterior_derivative.to_tau_ceti_smooth_form.api
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_positive.integral_value.api
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_positive.cup_eq_integral.fundamental_eq_tau_ceti
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_positive.cup_eq_integral.period_eq_integral_top_form
@[expose] public section
open CategoryTheory AlgebraicTopology.Singular AlgebraicGeometry
open scoped BigOperators Manifold ContDiff

attribute [local instance 2000] ModuleCat.Algebra.instLinear
/-- For a real-valued closed smooth complex `4`-form `α` on a smooth cubic fourfold, its
cup square is the comparison class of its wedge square, which is again real-valued. -/
theorem primitiveHodgeRiemann_primitive_form_positive_cup_eq_wedge_real
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    let _fourfold := «def.cubic_fourfold» F hF hhom hSmooth
    let Y := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    letI : AlgebraicGeometry.Smooth Y.hom := hSmooth
    letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
      HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
    letI : IsProjective Y.hom :=
      HodgeAtoms.cubicHypersurface_isProjective F hF hhom hSmooth
    letI : AlgebraicGeometry.IsIntegral Y.left :=
      (HodgeAtoms.cubicHypersurface_isIntegral F hF hhom hSmooth).1
    letI : QuasiSeparated Y.hom := inferInstance
    letI : QuasiSeparatedSpace Y.left := quasiSeparatedSpace_of_quasiSeparated Y.hom
    letI : ConnectedSpace Y.left := inferInstance
    letI : ConnectedSpace (AlgebraicGeometry.ComplexPoint Y) :=
      AlgebraicGeometry.ComplexPoint.connectedSpace Y
    let X := TopCat.of (AlgebraicGeometry.ComplexPoint Y)
    let _cp := HodgeAtoms.cubicFourfoldComplexPoints F hF hhom
    letI : SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)
    let RC := ModuleCat.of ℂ ℂ
    let cupC := X.singularCup ℂ (MonoidalCategory.leftUnitor RC).inv
      (MonoidalCategory.leftUnitor RC).hom 4 4 8 rfl
    letI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y) :=
      (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ (Fin 4 → ℂ)) rfl
        (AlgebraicGeometry.ComplexPoint Y)).2.1
    letI : T2Space (AlgebraicGeometry.ComplexPoint Y) :=
      (HodgeAtoms.analytic_manifold_orientation_fundamental_class 4 Y).1.2.2.1
    ∀ (α : (HodgeAtoms.closedForms (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1 (2 + 2)),
      (∀ (y : (AlgebraicGeometry.ComplexPoint Y)) (u : Fin (2 + 2) → TangentSpace 𝓘(ℝ, Fin 4 → ℂ) y), (α.1.1 y u).im = 0) →
      ∃ θ : TauCeti.complexClosedForms 𝓘(ℝ, Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)
          ((2 + 2) + (2 + 2)),
        θ.1 = TauCeti.SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
            (HodgeAtoms.toTauCetiSmoothForm 𝓘(ℝ, Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)
              (2 + 2) α.1)
            (HodgeAtoms.toTauCetiSmoothForm 𝓘(ℝ, Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)
              (2 + 2) α.1) ∧
        cupC ((HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1
            (2 + 2) α)
          ((HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1
            (2 + 2) α) =
          HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)
            ((2 + 2) + (2 + 2))
            (TauCeti.complexDeRhamCohomology.mk 𝓘(ℝ, Fin 4 → ℂ) ((2 + 2) + (2 + 2)) θ) ∧
        (∀ (y : (AlgebraicGeometry.ComplexPoint Y))
          (u : Fin ((2 + 2) + (2 + 2)) → TangentSpace 𝓘(ℝ, Fin 4 → ℂ) y),
          (θ.1.1 y u).im = 0) ∧
        θ.1 = TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM
          (TauCeti.complexClosedForms.re 𝓘(ℝ, Fin 4 → ℂ) θ).1 ∧
        (TauCeti.complexClosedForms.re 𝓘(ℝ, Fin 4 → ℂ) θ).1.1 =
          fun y => Complex.reCLM.compContinuousAlternatingMap
            (((HodgeAtoms.wedgeAlgebra 𝓘(ℝ, Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1
              (2 + 2) (2 + 2) α.1 α.1).1 y) := by
  intro _fourfold Y X _cp RC cupC α hreal
  letI : AlgebraicGeometry.Smooth Y.hom := hSmooth
  letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
    HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
  letI : IsProjective Y.hom :=
    HodgeAtoms.cubicHypersurface_isProjective F hF hhom hSmooth
  letI : AlgebraicGeometry.IsIntegral Y.left :=
    (HodgeAtoms.cubicHypersurface_isIntegral F hF hhom hSmooth).1
  letI : QuasiSeparated Y.hom := inferInstance
  letI : QuasiSeparatedSpace Y.left := quasiSeparatedSpace_of_quasiSeparated Y.hom
  letI : ConnectedSpace Y.left := inferInstance
  letI : ConnectedSpace (AlgebraicGeometry.ComplexPoint Y) :=
    AlgebraicGeometry.ComplexPoint.connectedSpace Y
  letI : SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)
  letI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y) :=
    (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ (Fin 4 → ℂ)) rfl
      (AlgebraicGeometry.ComplexPoint Y)).2.1
  letI : T2Space (AlgebraicGeometry.ComplexPoint Y) :=
    (HodgeAtoms.analytic_manifold_orientation_fundamental_class 4 Y).1.2.2.1
  letI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) 2 (AlgebraicGeometry.ComplexPoint Y) :=
    IsManifold.of_le (m := 2) (n := ∞) (by norm_num)
  haveI : CompactSpace (AlgebraicGeometry.ComplexPoint Y) :=
    (HodgeAtoms.analytic_manifold_orientation_fundamental_class 4 Y).1.1
  have hα0 : TauCeti.complexMextDerivₗ 𝓘(ℝ, Fin 4 → ℂ) (2 + 2)
      (HodgeAtoms.toTauCetiSmoothForm 𝓘(ℝ, Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y) (2 + 2) α.1) = 0 :=
    ((HodgeAtoms.closedForms (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).2.1 (2 + 2) α.1).mp α.2
  have hφclosed : HodgeAtoms.toTauCetiSmoothForm 𝓘(ℝ, Fin 4 → ℂ)
        (AlgebraicGeometry.ComplexPoint Y) (2 + 2) α.1 ∈
      TauCeti.complexClosedForms 𝓘(ℝ, Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y) (2 + 2) := by
    rw [TauCeti.mem_complexClosedForms, ← TauCeti.complexMextDerivₗ_apply]
    exact hα0
  let φ : TauCeti.complexClosedForms 𝓘(ℝ, Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y) (2 + 2) :=
    ⟨HodgeAtoms.toTauCetiSmoothForm 𝓘(ℝ, Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y) (2 + 2) α.1,
      hφclosed⟩
  let θ : TauCeti.complexClosedForms 𝓘(ℝ, Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)
      ((2 + 2) + (2 + 2)) :=
    ⟨TauCeti.SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) φ.1 φ.1,
      HodgeAtoms.deRhamWedgeClosed (AlgebraicGeometry.ComplexPoint Y) (2 + 2) (2 + 2) φ φ⟩
  have hclα : (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1 (2 + 2) α =
      HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y) (2 + 2)
        (TauCeti.complexDeRhamCohomology.mk 𝓘(ℝ, Fin 4 → ℂ) (2 + 2) φ) := by
    rw [HodgeAtoms.deRhamClass_fst_apply, HodgeAtoms.deRhamClassMap_eq]
    rfl
  have hcup : cupC ((HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1 (2 + 2) α)
        ((HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1 (2 + 2) α) =
      HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)
        ((2 + 2) + (2 + 2))
        (TauCeti.complexDeRhamCohomology.mk 𝓘(ℝ, Fin 4 → ℂ) ((2 + 2) + (2 + 2)) θ) := by
    rw [hclα]
    exact (HodgeAtoms.complexDeRhamComparison_wedgeWith_cup 𝓘(ℝ, Fin 4 → ℂ)
      (AlgebraicGeometry.ComplexPoint Y) (2 + 2) (2 + 2) φ φ θ rfl).symm
  have hφval : ∀ (y : AlgebraicGeometry.ComplexPoint Y)
      (v : Fin (2 + 2) → TangentSpace 𝓘(ℝ, Fin 4 → ℂ) y), (φ.1.1 y v).im = 0 := by
    intro y v
    exact hreal y v
  have hθreal : ∀ (y : AlgebraicGeometry.ComplexPoint Y)
      (u : Fin ((2 + 2) + (2 + 2)) → TangentSpace 𝓘(ℝ, Fin 4 → ℂ) y), (θ.1.1 y u).im = 0 := by
    intro y u
    have hterm : ∀ σ : Equiv.Perm (Fin ((2 + 2) + (2 + 2))),
        (Equiv.Perm.sign σ • (ContinuousLinearMap.mul ℝ ℂ
          (φ.1.1 y (fun i => u (σ (Fin.castAdd (2 + 2) i))))
          (φ.1.1 y (fun j => u (σ (Fin.natAdd (2 + 2) j)))))).im = 0 := by
      intro σ
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;>
        simp [Complex.mul_im, hφval]
    rw [TauCeti.SmoothForm.coe_wedgeWith, TauCeti.RoughForm.wedgeWith_apply]
    simp only [Complex.real_smul, Complex.ofReal_mul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_mul, add_zero, zero_add, Complex.im_sum, hterm,
      Finset.sum_const_zero]
  let θℝ : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)
      ((2 + 2) + (2 + 2)) :=
    TauCeti.complexClosedForms.re 𝓘(ℝ, Fin 4 → ℂ) θ
  have hθℝ1 : θℝ.1 = TauCeti.SmoothForm.mapCoeff Complex.reCLM θ.1 :=
    TauCeti.complexClosedForms.coe_re 𝓘(ℝ, Fin 4 → ℂ) θ
  have hθeq : θ.1 = TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM θℝ.1 := by
    apply Subtype.ext
    ext y u
    rw [hθℝ1]
    simp only [TauCeti.SmoothForm.coe_mapCoeff,
      TauCeti.RoughForm.mapCoeff_apply, ContinuousLinearMap.compContinuousAlternatingMap_coe,
      Function.comp_apply, Complex.ofRealCLM_apply, Complex.reCLM_apply]
    apply Complex.ext
    · simp
    · simp [hθreal y u]
  have hθsection : θ.1.1 = ((HodgeAtoms.wedgeAlgebra 𝓘(ℝ, Fin 4 → ℂ)
      (AlgebraicGeometry.ComplexPoint Y)).1 (2 + 2) (2 + 2) α.1 α.1).1 := by
    have h := HodgeAtoms.kahlerLefschetzWedgeClosed_nativeWedge 𝓘(ℝ, Fin 4 → ℂ)
      (a := α.1) (b := α.1)
    have h2 := congrArg Subtype.val h
    rw [HodgeAtoms.toTauCetiSmoothForm_val] at h2
    exact h2.symm
  have hθℝval : θℝ.1.1 = fun y => Complex.reCLM.compContinuousAlternatingMap
      (((HodgeAtoms.wedgeAlgebra 𝓘(ℝ, Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1
        (2 + 2) (2 + 2) α.1 α.1).1 y) := by
    funext y
    ext u
    rw [hθℝ1]
    simp only [TauCeti.SmoothForm.coe_mapCoeff,
      TauCeti.RoughForm.mapCoeff_apply, ContinuousLinearMap.compContinuousAlternatingMap_coe,
      Function.comp_apply, hθsection]
  exact ⟨θ, rfl, hcup, hθreal, hθeq, hθℝval⟩

/-- The Kronecker evaluation of the cup square of the de Rham class of a closed `(2,2)` form `α` on the complex fundamental class equals the integral of the real part `Re(α ∧ α)` over `X(ℂ)`. -/
@[blueprint "ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_positive.cup_eq_integral"]
theorem primitiveHodgeRiemann_primitive_form_positive_cup_eq_integral
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    let _fourfold := «def.cubic_fourfold» F hF hhom hSmooth
    let Y := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    letI : AlgebraicGeometry.Smooth Y.hom := hSmooth
    letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
      HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
    letI : IsProjective Y.hom :=
      HodgeAtoms.cubicHypersurface_isProjective F hF hhom hSmooth
    letI : AlgebraicGeometry.IsIntegral Y.left :=
      (HodgeAtoms.cubicHypersurface_isIntegral F hF hhom hSmooth).1
    letI : QuasiSeparated Y.hom := inferInstance
    letI : QuasiSeparatedSpace Y.left := quasiSeparatedSpace_of_quasiSeparated Y.hom
    letI : ConnectedSpace Y.left := inferInstance
    letI : ConnectedSpace (AlgebraicGeometry.ComplexPoint Y) :=
      AlgebraicGeometry.ComplexPoint.connectedSpace Y
    let X := TopCat.of (AlgebraicGeometry.ComplexPoint Y)
    let _cp := HodgeAtoms.cubicFourfoldComplexPoints F hF hhom
    letI : SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)
    let fundamental := Classical.choose (ExistsUnique.exists
      (HodgeAtoms.integral_complex_fundamental_class 4 Y))
    let fundamentalC := HodgeAtoms.integralToComplexHomology (AlgebraicGeometry.ComplexPoint Y) 8 fundamental
    let RC := ModuleCat.of ℂ ℂ
    let cupC := X.singularCup ℂ (MonoidalCategory.leftUnitor RC).inv
      (MonoidalCategory.leftUnitor RC).hom 4 4 8 rfl
    letI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y) :=
      (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ (Fin 4 → ℂ)) rfl
        (AlgebraicGeometry.ComplexPoint Y)).2.1
    letI : T2Space (AlgebraicGeometry.ComplexPoint Y) :=
      (HodgeAtoms.analytic_manifold_orientation_fundamental_class 4 Y).1.2.2.1
    ∀ (α : (HodgeAtoms.closedForms (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1 (2 + 2)),
      (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y) (2 + 2)) α.1 ∈
            (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).typeForms
              (F := ℂ) 2 2 →
      (∀ (y : (AlgebraicGeometry.ComplexPoint Y)) (u : Fin (2 + 2) → TangentSpace 𝓘(ℝ, Fin 4 → ℂ) y), (α.1.1 y u).im = 0) →
      α ≠ 0 →
      (X.singularKronecker ℂ 8 (cupC ((HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1 (2 + 2) α) ((HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1 (2 + 2) α))).hom fundamentalC =
        ((primitiveFormIntegral F hF hhom α : ℝ) : ℂ) := by
  intro _fourfold Y X _cp fundamental fundamentalC RC cupC α _htype hreal _hne
  letI : AlgebraicGeometry.Smooth Y.hom := hSmooth
  letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
    HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
  letI : IsProjective Y.hom :=
    HodgeAtoms.cubicHypersurface_isProjective F hF hhom hSmooth
  letI : AlgebraicGeometry.IsIntegral Y.left :=
    (HodgeAtoms.cubicHypersurface_isIntegral F hF hhom hSmooth).1
  letI : QuasiSeparated Y.hom := inferInstance
  letI : QuasiSeparatedSpace Y.left := quasiSeparatedSpace_of_quasiSeparated Y.hom
  letI : ConnectedSpace Y.left := inferInstance
  letI : ConnectedSpace (AlgebraicGeometry.ComplexPoint Y) :=
    AlgebraicGeometry.ComplexPoint.connectedSpace Y
  letI : SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)
  letI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y) :=
    (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ (Fin 4 → ℂ)) rfl
      (AlgebraicGeometry.ComplexPoint Y)).2.1
  letI : T2Space (AlgebraicGeometry.ComplexPoint Y) :=
    (HodgeAtoms.analytic_manifold_orientation_fundamental_class 4 Y).1.2.2.1
  haveI : CompactSpace (AlgebraicGeometry.ComplexPoint Y) :=
    (HodgeAtoms.analytic_manifold_orientation_fundamental_class 4 Y).1.1
  obtain ⟨θ, _hθ1, hcup, _hθreal, hθeq, hθℝval⟩ :=
    primitiveHodgeRiemann_primitive_form_positive_cup_eq_wedge_real F hF hhom hSmooth α hreal
  have hA : fundamental =
      (TauCeti.uliftIntHomologyIso (TopCat.of (AlgebraicGeometry.ComplexPoint Y))
          ((2 + 2) + (2 + 2))).hom.hom
        ((((TauCeti.complexManifoldOrientation (Fin 4 → ℂ)
            (AlgebraicGeometry.ComplexPoint Y)).reindex
          (finCongr (show 2 * Module.finrank ℂ (Fin 4 → ℂ) = (2 + 2) + (2 + 2) by simp))).toHomologicalOrientation
          (show Module.finrank ℝ (Fin 4 → ℂ) = (2 + 2) + (2 + 2) by
            rw [Module.finrank_pi_fintype]; simp [Complex.finrank_real_complex])).fundamentalClass
          (show Module.finrank ℝ (Fin 4 → ℂ) = (2 + 2) + (2 + 2) by
            rw [Module.finrank_pi_fintype]; simp [Complex.finrank_real_complex])) :=
    cupEqIntegral_fundamental_eq_tauCeti F hF hhom hSmooth
  have hfund : fundamentalC =
      HodgeAtoms.integralToComplexHomology (AlgebraicGeometry.ComplexPoint Y) 8
        ((TauCeti.uliftIntHomologyIso (TopCat.of (AlgebraicGeometry.ComplexPoint Y))
            ((2 + 2) + (2 + 2))).hom.hom
          ((((TauCeti.complexManifoldOrientation (Fin 4 → ℂ)
              (AlgebraicGeometry.ComplexPoint Y)).reindex
            (finCongr (show 2 * Module.finrank ℂ (Fin 4 → ℂ) = (2 + 2) + (2 + 2) by simp))).toHomologicalOrientation
            (show Module.finrank ℝ (Fin 4 → ℂ) = (2 + 2) + (2 + 2) by
              rw [Module.finrank_pi_fintype]; simp [Complex.finrank_real_complex])).fundamentalClass
            (show Module.finrank ℝ (Fin 4 → ℂ) = (2 + 2) + (2 + 2) by
              rw [Module.finrank_pi_fintype]; simp [Complex.finrank_real_complex]))) :=
    congrArg (⇑(HodgeAtoms.integralToComplexHomology (AlgebraicGeometry.ComplexPoint Y) 8)) hA
  have hB : (X.singularKronecker ℂ ((2 + 2) + (2 + 2))
        (HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, Fin 4 → ℂ)
          (AlgebraicGeometry.ComplexPoint Y) ((2 + 2) + (2 + 2))
          (TauCeti.complexDeRhamCohomology.mk 𝓘(ℝ, Fin 4 → ℂ)
            ((2 + 2) + (2 + 2)) θ))).hom
      (HodgeAtoms.integralToComplexHomology (AlgebraicGeometry.ComplexPoint Y)
        ((2 + 2) + (2 + 2))
        ((TauCeti.uliftIntHomologyIso (TopCat.of (AlgebraicGeometry.ComplexPoint Y))
            ((2 + 2) + (2 + 2))).hom.hom
          ((((TauCeti.complexManifoldOrientation (Fin 4 → ℂ)
              (AlgebraicGeometry.ComplexPoint Y)).reindex
            (finCongr (show 2 * Module.finrank ℂ (Fin 4 → ℂ) = (2 + 2) + (2 + 2) by simp))).toHomologicalOrientation
            (show Module.finrank ℝ (Fin 4 → ℂ) = (2 + 2) + (2 + 2) by
              rw [Module.finrank_pi_fintype]; simp [Complex.finrank_real_complex])).fundamentalClass
            (show Module.finrank ℝ (Fin 4 → ℂ) = (2 + 2) + (2 + 2) by
              rw [Module.finrank_pi_fintype]; simp [Complex.finrank_real_complex])))) =
      ((TauCeti.integralTopForm
        ((TauCeti.complexManifoldOrientation (Fin 4 → ℂ)
          (AlgebraicGeometry.ComplexPoint Y)).reindex
          (finCongr (show 2 * Module.finrank ℂ (Fin 4 → ℂ) = (2 + 2) + (2 + 2) by simp)))
        (TauCeti.complexClosedForms.re 𝓘(ℝ, Fin 4 → ℂ) θ).1.1 : ℝ) : ℂ) :=
    cupEqIntegral_period_eq_integralTopForm F hF hhom hSmooth
      (TauCeti.complexClosedForms.re 𝓘(ℝ, Fin 4 → ℂ) θ) θ hθeq
  rw [hcup, hfund]
  refine hB.trans ?_
  congr 1
  rw [hθℝval]
  exact (primitiveFormIntegral_eq_integralTopForm F hF hhom α).symm

end
