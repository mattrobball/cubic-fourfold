module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import HodgeAtoms.Nodes.«def».cubic_fourfold
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import Other.AlgebraicGeometry.ComplexPoint.SmoothConnected
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_positive.integral_pos31
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_positive.cup_eq_integral31
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_positive.integral_value31.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.complex_points.zero_locus
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Metric
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class_public.analytic_manifold_orientation_fundamental_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.smooth_forms_of_type_pq_public.smoothKFormsToSmoothFormEquiv
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient_public.cubicHypersurface_isProjective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four
@[expose] public section
open CategoryTheory AlgebraicTopology.Singular AlgebraicGeometry
open scoped BigOperators Manifold ContDiff

attribute [local instance 2000] ModuleCat.Algebra.instLinear
/-- On a smooth cubic fourfold with any Kähler metric, a nonzero closed primitive complex
`(3,1)`-form `α` together with its pointwise conjugate `ψ` has negative self-intersection:
the Kronecker evaluation of the cup product of their de Rham classes on the complex
fundamental class is a negative real number. -/
@[blueprint "ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_positive31"]
theorem primitiveHodgeRiemann_primitive_form_positive31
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
    letI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ω (AlgebraicGeometry.ComplexPoint Y) :=
      TauCeti.ComplexManifold.isManifold_real (n := ω)
    letI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y) :=
      IsManifold.of_le (n := ω) le_top
    letI : T2Space (AlgebraicGeometry.ComplexPoint Y) :=
      (HodgeAtoms.analytic_manifold_orientation_fundamental_class 4 Y).1.2.2.1
    ∀ (σ : TauCeti.SmoothTwoForm 𝓘(ℝ, Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)) (hσ : σ.IsKahler (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y))) (α : (HodgeAtoms.closedForms (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1 (3 + 1)) (ψ : (HodgeAtoms.closedForms (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1 (3 + 1)),
      (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y) (3 + 1)) α.1 ∈
            (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).typeForms
              (F := ℂ) 3 1 →
      (∀ (y : (AlgebraicGeometry.ComplexPoint Y)) (u : Fin (3 + 1) → TangentSpace 𝓘(ℝ, Fin 4 → ℂ) y), (ψ.1.1 y u) = starRingEnd ℂ ((α.1.1 y) u)) →
      (HodgeAtoms.wedgeAlgebra (𝓘(ℝ, Fin 4 → ℂ)) (AlgebraicGeometry.ComplexPoint Y)).1 2 (3 + 1)
            ((HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y) 2).symm (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM σ))
            α.1 = 0 →
      α ≠ 0 →
      ∃ r : ℝ, r < 0 ∧
        (X.singularKronecker ℂ 8 (cupC ((HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1 (3 + 1) α) ((HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1 (3 + 1) ψ))).hom fundamentalC = (r : ℂ) := by
  intro _fourfold Y X _cp fundamental fundamentalC RC cupC σ hσ α ψ htype hψval hwedge hne
  letI : AlgebraicGeometry.Smooth Y.hom := hSmooth
  letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
    HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
  letI : IsProjective Y.hom :=
    HodgeAtoms.cubicHypersurface_isProjective F hF hhom hSmooth
  letI : AlgebraicGeometry.IsIntegral Y.left :=
    (HodgeAtoms.cubicHypersurface_isIntegral F hF hhom hSmooth).1
  letI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y) :=
    (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ (Fin 4 → ℂ)) rfl
      (AlgebraicGeometry.ComplexPoint Y)).2.1
  obtain ⟨r, hr_neg, hr_eq⟩ :=
    primitiveHodgeRiemann_primitive_form_positive_integral_neg31 F hF hhom hSmooth σ hσ α ψ htype hψval hwedge hne
  have hcup :=
    primitiveHodgeRiemann_primitive_form_positive_cup_eq_integral31 F hF hhom hSmooth α ψ hψval
  exact ⟨r, hr_neg, hcup.trans (congrArg (fun x : ℝ => (x : ℂ))
    ((primitiveFormIntegral31_eq_integralTopForm F hF hhom α ψ).trans hr_eq.symm))⟩

end
