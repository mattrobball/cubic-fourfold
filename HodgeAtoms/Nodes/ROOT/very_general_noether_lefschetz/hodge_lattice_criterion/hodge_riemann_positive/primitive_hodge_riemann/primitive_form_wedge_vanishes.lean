module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import Other.AlgebraicGeometry.ComplexPoint.SmoothConnected
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.child2
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_wedge_vanishes.alpha_ne_zero
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_wedge_vanishes.wedge_zero
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.serre_core_chern_class
public import HodgeAtoms.Nodes.def.concept.stable_map_polarization.data_leaf1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Metric
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.serre_core_chern_class.complex_chart_coordinate
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.harmonic_forms_public.smoothHermitianHodgeData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class_public.analytic_manifold_orientation_fundamental_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient.ambient_comparison
public import Mathlib.Data.Finsupp.Interval
@[expose] public section
open CategoryTheory AlgebraicTopology.Singular AlgebraicGeometry
open scoped BigOperators Manifold ContDiff

/- `ModuleCat ℤ` carries two `ℤ`-linear structures: the preadditive one (found by default) and the
module one `ModuleCat.Algebra.instLinear`, for which Mathlib provides `MonoidalLinear ℤ (ModuleCat ℤ)`.
Tau Ceti's cup at `k = ℤ` needs the latter (as do `HodgeAtoms.singularCohomologyGSemiring` and
`HodgeAtoms.singularCochainULiftIso` at `k = ℤ`). -/
attribute [local instance 2000] ModuleCat.Algebra.instLinear
set_option cleanup.letToHave false in
/-- For a real harmonic form of type `(2,2)` whose class is a real primitive class, wedging with the Kähler form vanishes and the form is nonzero. -/
@[blueprint "primitive_form_wedge_vanishes"]
theorem primitiveHodgeRiemann_primitive_form_wedge_vanishes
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
    let i : Y ⟶ (standardProjectiveO1 5).1 :=
      Over.homMk (HodgeAtoms.cubicHypersurfaceInclusion F hF hhom) (by
        let hc := HodgeAtoms.cubicAmbientProjectiveSpaceComparison
        have hi := HodgeAtoms.cubicHypersurfaceStructureMapFactorization F hF hhom
          (Classical.choose hc) (Classical.choose_spec hc)
        rw [Classical.choose_spec hc] at hi
        letI : GradedRing (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) :=
          MvPolynomial.gradedAlgebra
        rw [show (standardProjectiveO1 5).1.hom =
          Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) ≫
            Spec.map (CommRingCat.ofHom
              (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 0))) from by
          change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) = _
          rw [Proj.toSpecCoeff_def]]
        exact hi)
    let A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left :=
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i.left).obj
        (standardProjectiveO1 5).2
    let h := HodgeAtoms.algebraicLineBundleFirstChernClass Y 4 A
    let cup22 := fun (a : AlgebraicTopology.Singular.Cohomology ℤ (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) 2)
        (b : AlgebraicTopology.Singular.Cohomology ℤ (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) 2) ↦
      (HodgeAtoms.cochainModelComparison ℤ (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) 4).inv
        ((TopCat.of (AlgebraicGeometry.ComplexPoint Y)).singularCup ℤ (CategoryTheory.MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℤ ℤ)).inv
          (CategoryTheory.MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℤ ℤ)).hom 2 2 4 rfl
          ((HodgeAtoms.cochainModelComparison ℤ (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) 2).hom a) ((HodgeAtoms.cochainModelComparison ℤ (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) 2).hom b))
    let h2 := cup22 h h
    let H4_R := X.singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 4
    let H4_C := X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 4
    let c : H4_R → H4_C := fun v ↦
      (HodgeAtoms.singularCohomologyULiftEquiv ℂ X 4)
        ((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) X).1.2 4
          ((HodgeAtoms.singularCohomologyULiftEquiv ℝ X 4).symm v))
    let h2_Z := (HodgeAtoms.cochainModelComparison ℤ X 4).hom h2
    let h2_R : H4_R :=
      (HodgeAtoms.singularCohomologyULiftEquiv ℝ X 4)
        ((HodgeAtoms.singularCoefficientChange (Int.castRingHom ℝ) X).1.2 4
          ((HodgeAtoms.singularCohomologyULiftEquiv ℤ X 4).symm h2_Z))
    letI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ω (AlgebraicGeometry.ComplexPoint Y) :=
      TauCeti.ComplexManifold.isManifold_real (n := ω)
    letI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y) :=
      IsManifold.of_le (n := ω) le_top
    let H22 := (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).2 2 2
    let pairings := Classical.choose (ExistsUnique.exists (intersectionPairingExists F hF hhom hSmooth))
    let _q_C := pairings.1
    let q_R := pairings.2
    let h_R : X.singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 2 :=
      (HodgeAtoms.singularCohomologyULiftEquiv ℝ X 2)
        ((HodgeAtoms.singularCoefficientChange (Int.castRingHom ℝ) X).1.2 2
          ((HodgeAtoms.singularCohomologyULiftEquiv ℤ X 2).symm
            ((HodgeAtoms.cochainModelComparison ℤ X 2).hom h)))
    let RR := ModuleCat.of ℝ ℝ
    let cupR : H4_R → X.singularCohomology RR ℝ RR 6 := fun v ↦
      X.singularCup ℝ (MonoidalCategory.leftUnitor RR).inv (MonoidalCategory.leftUnitor RR).hom
        2 4 6 rfl h_R v
    letI : T2Space (AlgebraicGeometry.ComplexPoint Y) :=
      (HodgeAtoms.analytic_manifold_orientation_fundamental_class 4 Y).1.2.2.1
    let H2_R := X.singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 2
    let H2_C := X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2
    let c2 : H2_R → H2_C := fun w ↦
      (HodgeAtoms.singularCohomologyULiftEquiv ℂ X 2)
        ((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) X).1.2 2
          ((HodgeAtoms.singularCohomologyULiftEquiv ℝ X 2).symm w))
    let cl2 := (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1 2
    ∀ (m : ℤ) (σ : TauCeti.SmoothTwoForm 𝓘(ℝ, Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)) (hσ : σ.IsKahler (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y))),
      m ≠ 0 →
      ∀ η : (HodgeAtoms.closedForms (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1 2,
        (η.1 : ∀ y : (AlgebraicGeometry.ComplexPoint Y), TangentSpace 𝓘(ℝ, Fin 4 → ℂ) y [⋀^Fin 2]→L[ℝ] ℂ) =
          (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM σ).1 →
        cl2 η = m • c2 h_R →
        ∀ v : H4_R, cupR v = 0 → v ≠ 0 →
        ∀ α : (HodgeAtoms.closedForms (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1 (2 + 2),
          ((HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y) (2 + 2)) α.1 ∈
            (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).typeForms
              (F := ℂ) 2 2 ∧
          (∀ (y : (AlgebraicGeometry.ComplexPoint Y)) (u : Fin (2 + 2) → TangentSpace 𝓘(ℝ, Fin 4 → ℂ) y), (α.1.1 y u).im = 0) ∧
          α.1 ∈ (HodgeAtoms.smoothHermitianHodgeData hσ.compatible.metric
            (fun x v w => by
              convert hσ.compatible.metric_inner_apply_apply x v w using 3 <;>
                exact (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply (E := Fin 4 → ℂ) x _).symm)).2.2.1 (2 + 2) ∧
          (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1 (2 + 2) α = c v) →
          (HodgeAtoms.wedgeAlgebra (𝓘(ℝ, Fin 4 → ℂ)) (AlgebraicGeometry.ComplexPoint Y)).1 2 (2 + 2)
            ((HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y) 2).symm (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM σ))
            α.1 = 0 ∧ α ≠ 0 := by
  intro _fourfold Y X _cp i A h cup22 h2 H4_R H4_C c h2_Z h2_R H22
    pairings _q_C q_R h_R RR cupR H2_R H2_C c2 cl2
  intro m σ hσ hm η hη hcl2 v hcup hv α hα
  haveI : AlgebraicGeometry.Smooth Y.hom := hSmooth
  haveI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
    HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
  haveI : IsProjective Y.hom :=
    HodgeAtoms.cubicHypersurface_isProjective F hF hhom hSmooth
  haveI : AlgebraicGeometry.IsIntegral Y.left :=
    (HodgeAtoms.cubicHypersurface_isIntegral F hF hhom hSmooth).1
  haveI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ω (AlgebraicGeometry.ComplexPoint Y) :=
    TauCeti.ComplexManifold.isManifold_real (n := ω)
  haveI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y) :=
    IsManifold.of_le (n := ω) le_top
  haveI : T2Space (AlgebraicGeometry.ComplexPoint Y) :=
    (HodgeAtoms.analytic_manifold_orientation_fundamental_class 4 Y).1.2.2.1
  haveI : SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ)
      (AlgebraicGeometry.ComplexPoint Y)
  -- The child `wedge_zero` still states its hyperplane class through a holomorphic bundle
  -- core; `serreCore_integralFirstChernClass` identifies it with `h`, so transport the
  -- hypotheses about `h_R` back to that form before applying the child.
  let bundleDataOld := HodgeAtoms.hyperplaneCycleClass F hF hhom hSmooth
  let Lold := Classical.choose bundleDataOld
  let hLold := (Classical.choose_spec bundleDataOld).1
  let h_old := HodgeAtoms.integralFirstChernClass 4 (AlgebraicGeometry.ComplexPoint Y) Lold.Fiber
  have h_chern : h_old = h := by
    change HodgeAtoms.integralFirstChernClass 4
      (AlgebraicGeometry.ComplexPoint Y) Lold.Fiber = _
    exact HodgeAtoms.serreCore_integralFirstChernClass F hF hhom hSmooth
      i rfl Lold hLold (Classical.choose_spec bundleDataOld).2.1
      (by
        simpa [Lold, HodgeAtoms.complexChartCoordinate_eq_mk] using
          (Classical.choose_spec bundleDataOld).2.2.1)
  have hcl2' : cl2 η = m • c2
      ((HodgeAtoms.singularCohomologyULiftEquiv ℝ X 2)
        ((HodgeAtoms.singularCoefficientChange (Int.castRingHom ℝ) X).1.2 2
          ((HodgeAtoms.singularCohomologyULiftEquiv ℤ X 2).symm
            ((HodgeAtoms.cochainModelComparison ℤ X 2).hom h_old)))) := by
    rw [h_chern]
    exact hcl2
  have hcup' : (X.singularCup ℝ (MonoidalCategory.leftUnitor RR).inv
      (MonoidalCategory.leftUnitor RR).hom 2 4 6 rfl
      ((HodgeAtoms.singularCohomologyULiftEquiv ℝ X 2)
        ((HodgeAtoms.singularCoefficientChange (Int.castRingHom ℝ) X).1.2 2
          ((HodgeAtoms.singularCohomologyULiftEquiv ℤ X 2).symm
            ((HodgeAtoms.cochainModelComparison ℤ X 2).hom h_old)))) v) = 0 := by
    rw [h_chern]
    exact hcup
  have hAlpha : α ≠ 0 :=
    primitiveHodgeRiemann_primitive_form_wedge_vanishes_alpha_ne_zero
      F hF hhom hSmooth v hv α hα.2.2.2
  have hWedge :=
    primitiveHodgeRiemann_primitive_form_wedge_vanishes_wedge_zero
      F hF hhom hSmooth m σ hσ hm η hη hcl2' v hcup' hv α hα
  exact ⟨hWedge, hAlpha⟩

end
