module
public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.ComplexPoint.SmoothConnected
public import HodgeAtoms.Nodes.«def».cubic_fourfold
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.complex_points.zero_locus
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_harmonic_representative_aux
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Metric
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.harmonic_forms_public.smoothHermitianHodgeData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class_public.analytic_manifold_orientation_fundamental_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient_public.cubicHypersurface_isProjective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four
@[expose] public section
open CategoryTheory AlgebraicTopology.Singular AlgebraicGeometry
open scoped BigOperators Manifold ContDiff
/-- For any Kähler metric on a smooth cubic fourfold, every real degree-four class whose complexification lies in the Hodge component `H^{2,2}` is represented by a harmonic closed form of type `(2,2)`. -/
@[blueprint "primitive_form_harmonic_representative"]
theorem primitiveHodgeRiemann_primitive_form_harmonic_representative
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
    letI : IsProper Y.hom := IsProjective.isProper (f := Y.hom)
    let H4_R := X.singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 4
    let H4_C := X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 4
    let c : H4_R → H4_C := fun v ↦
      (HodgeAtoms.actualComplexPointSingularCohomologyULiftIso Y ℂ 4).hom
        ((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) X).1.2 4
          ((HodgeAtoms.actualComplexPointSingularCohomologyULiftIso Y ℝ 4).inv v))
    letI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y) :=
      (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ (Fin 4 → ℂ)) rfl
        (AlgebraicGeometry.ComplexPoint Y)).2.1
    let H22 := (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).2 2 2
    letI : T2Space (AlgebraicGeometry.ComplexPoint Y) :=
      (HodgeAtoms.analytic_manifold_orientation_fundamental_class 4 Y).1.2.2.1
    ∀ (σ : TauCeti.SmoothTwoForm 𝓘(ℝ, Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)) (hσ : σ.IsKahler (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y))),
      ∀ v : H4_R, c v ∈ H22 →
        ∃ α : (HodgeAtoms.closedForms (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1 (2 + 2),
          (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y) (2 + 2)) α.1 ∈
            (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).typeForms
              (F := ℂ) 2 2 ∧
          α.1 ∈ (HodgeAtoms.smoothHermitianHodgeData hσ.compatible.metric
            (fun x v w => by
              convert hσ.compatible.metric_inner_apply_apply x v w using 3 <;>
                exact (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply (E := Fin 4 → ℂ) x _).symm)).2.2.1 (2 + 2) ∧
          (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1 (2 + 2) α = c v := by
  intro _fourfold Y X _cp H4_R H4_C c H22
  intro σ hσ v hv
  have hClass : c v ∈ H22 := hv
  letI : AlgebraicGeometry.Smooth Y.hom := hSmooth
  let hRD := HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
  letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom := hRD
  letI : IsProjective Y.hom :=
    HodgeAtoms.cubicHypersurface_isProjective F hF hhom hSmooth
  letI : AlgebraicGeometry.IsIntegral Y.left :=
    (HodgeAtoms.cubicHypersurface_isIntegral F hF hhom hSmooth).1
  letI : QuasiSeparated Y.hom := inferInstance
  letI : QuasiSeparatedSpace Y.left := quasiSeparatedSpace_of_quasiSeparated Y.hom
  letI : ConnectedSpace Y.left := inferInstance
  letI : ConnectedSpace (AlgebraicGeometry.ComplexPoint Y) :=
    AlgebraicGeometry.ComplexPoint.connectedSpace Y
  letI : ChartedSpace (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y) :=
    @AlgebraicGeometry.ComplexPoint.instChartedSpaceForallFinComplexOfSmoothOfRelativeDimensionHomScheme Y 4 hRD
  letI : SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)
  letI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y) :=
    (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ (Fin 4 → ℂ)) rfl
      (AlgebraicGeometry.ComplexPoint Y)).2.1
  letI : T2Space (AlgebraicGeometry.ComplexPoint Y) :=
    (HodgeAtoms.analytic_manifold_orientation_fundamental_class 4 Y).1.2.2.1
  have hRepresentative := HodgeAtoms.kahlerHodgeClassHarmonicRepresentative
    (E := Fin 4 → ℂ) (X := AlgebraicGeometry.ComplexPoint Y) σ hσ
    (2 : ℤ) (2 : ℤ) (by norm_num) (by norm_num)
  exact hRepresentative ⟨c v, hClass⟩

end
