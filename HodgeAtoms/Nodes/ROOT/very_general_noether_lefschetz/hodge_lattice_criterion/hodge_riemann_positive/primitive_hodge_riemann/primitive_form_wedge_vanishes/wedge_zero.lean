module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import Other.AlgebraicGeometry.ComplexPoint.SmoothConnected
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.child2
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_wedge_vanishes.wedge_zero.wedge_cup_zero
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_wedge_vanishes.wedge_zero.de_rham_class_fst
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_wedge_vanishes.wedge_zero.kahler_wedge_zero
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Metric
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.harmonic_forms_public.smoothHermitianHodgeData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class_public.analytic_manifold_orientation_fundamental_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class_public.hyperplaneCycleClass
@[expose] public section
open CategoryTheory AlgebraicTopology.Singular AlgebraicGeometry
open scoped BigOperators Manifold ContDiff
set_option cleanup.letToHave false in
/-- The wedge with the Kähler form vanishes for a primitive harmonic class. -/
@[blueprint "ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_wedge_vanishes.wedge_zero"]
theorem primitiveHodgeRiemann_primitive_form_wedge_vanishes_wedge_zero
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
    let bundleData := HodgeAtoms.hyperplaneCycleClass F hF hhom hSmooth
    let L := Classical.choose bundleData
    let hL := (Classical.choose_spec bundleData).1
    letI : L.IsContMDiff 𝓘(ℂ, Fin 4 → ℂ) ω := hL
    let h := HodgeAtoms.integralFirstChernClass 4 (AlgebraicGeometry.ComplexPoint Y) L.Fiber
    letI : Linear ℤ (ModuleCat ℤ) := ModuleCat.Algebra.instLinear
    let cup22 := fun (a : AlgebraicTopology.Singular.Cohomology ℤ (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) 2)
        (b : AlgebraicTopology.Singular.Cohomology ℤ (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) 2) ↦
      (HodgeAtoms.cochainModelComparison ℤ (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) 4).inv
        ((TopCat.of (AlgebraicGeometry.ComplexPoint Y)).singularCup ℤ (CategoryTheory.MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℤ ℤ)).inv
          (CategoryTheory.MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℤ ℤ)).hom 2 2 4 rfl
          ((HodgeAtoms.cochainModelComparison ℤ (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) 2).hom a) ((HodgeAtoms.cochainModelComparison ℤ (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) 2).hom b))
    let h2 := cup22 h h
    let EU : ∀ (k : Type) [CommRing k],
        X.singularCohomology (ModuleCat.of k (ULift.{0} k)) k (ModuleCat.of k (ULift.{0} k)) 4 ≅
          X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) 4 :=
      fun k _ ↦ (HomologicalComplex.homologyFunctor _ _ 4).mapIso (HodgeAtoms.singularCochainULiftIso k X).1
    let H4_R := X.singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 4
    let H4_C := X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 4
    let c : H4_R → H4_C := fun v ↦
      (EU ℂ).hom ((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) X).1.2 4 ((EU ℝ).inv v))
    let h2_Z := (HodgeAtoms.cochainModelComparison ℤ X 4).hom h2
    let h2_R : H4_R :=
      (EU ℝ).hom ((HodgeAtoms.singularCoefficientChange (Int.castRingHom ℝ) X).1.2 4 ((EU ℤ).inv h2_Z))
    letI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y) :=
      (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ (Fin 4 → ℂ)) rfl
        (AlgebraicGeometry.ComplexPoint Y)).2.1
    let H22 := (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).2 2 2
    let pairings := Classical.choose (ExistsUnique.exists (intersectionPairingExists F hF hhom hSmooth))
    let _q_C := pairings.1
    let q_R := pairings.2
    let EU2 : ∀ (k : Type) [CommRing k],
        X.singularCohomology (ModuleCat.of k (ULift.{0} k)) k (ModuleCat.of k (ULift.{0} k)) 2 ≅
          X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) 2 :=
      fun k _ ↦ (HomologicalComplex.homologyFunctor _ _ 2).mapIso (HodgeAtoms.singularCochainULiftIso k X).1
    let h_R : X.singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 2 :=
      (EU2 ℝ).hom ((HodgeAtoms.singularCoefficientChange (Int.castRingHom ℝ) X).1.2 2
        ((EU2 ℤ).inv ((HodgeAtoms.cochainModelComparison ℤ X 2).hom h)))
    let RR := ModuleCat.of ℝ ℝ
    let cupR : H4_R → X.singularCohomology RR ℝ RR 6 := fun v ↦
      X.singularCup ℝ (MonoidalCategory.leftUnitor RR).inv (MonoidalCategory.leftUnitor RR).hom
        2 4 6 rfl h_R v
    letI : T2Space (AlgebraicGeometry.ComplexPoint Y) :=
      (HodgeAtoms.analytic_manifold_orientation_fundamental_class 4 Y).1.2.2.1
    let H2_R := X.singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 2
    let H2_C := X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2
    let c2 : H2_R → H2_C := fun w ↦
      (EU2 ℂ).hom ((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) X).1.2 2 ((EU2 ℝ).inv w))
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
            α.1 = 0 := by
  intro _fourfold Y X _cp bundleData L hL h cup22 h2 EU H4_R H4_C c h2_Z h2_R H22 pairings _q_C q_R
    EU2 h_R RR cupR H2_R H2_C c2 cl2 m σ hσ _hm η hη hcl v hcup _hv α hα
  have : AlgebraicGeometry.Smooth Y.hom := hSmooth
  have : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
    HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
  have : IsProjective Y.hom :=
    HodgeAtoms.cubicHypersurface_isProjective F hF hhom hSmooth
  have : AlgebraicGeometry.IsIntegral Y.left :=
    (HodgeAtoms.cubicHypersurface_isIntegral F hF hhom hSmooth).1
  have : T2Space (AlgebraicGeometry.ComplexPoint Y) :=
    (HodgeAtoms.analytic_manifold_orientation_fundamental_class 4 Y).1.2.2.1
  have : SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ)
      (AlgebraicGeometry.ComplexPoint Y)
  have : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y) :=
    (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ (Fin 4 → ℂ)) rfl
      (AlgebraicGeometry.ComplexPoint Y)).2.1
  have hη' : η.1 = (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := Fin 4 → ℂ)
      (AlgebraicGeometry.ComplexPoint Y) 2).symm (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM σ) :=
    Subtype.ext hη
  have hcup0 := HodgeAtoms.cup_deRhamClassMap_eq_zero_of_realCup_eq_zero
    (E := Fin 4 → ℂ) (X := AlgebraicGeometry.ComplexPoint Y)
    2 (2 + 2) m h_R v hcup η (by rw [← HodgeAtoms.deRhamClass_fst_apply]; exact hcl) α
    (by rw [← HodgeAtoms.deRhamClass_fst_apply]; exact hα.2.2.2)
  exact HodgeAtoms.kahlerWedge_eq_zero_of_cup_eq_zero
    (E := Fin 4 → ℂ) (X := AlgebraicGeometry.ComplexPoint Y)
    σ hσ (2 + 2) η hη' α hα.2.2.1 hcup0
end
