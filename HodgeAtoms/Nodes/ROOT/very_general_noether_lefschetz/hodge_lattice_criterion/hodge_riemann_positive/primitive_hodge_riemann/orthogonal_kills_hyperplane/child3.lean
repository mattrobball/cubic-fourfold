module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cubic_fourfold
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import Other.AlgebraicGeometry.ComplexPoint.SmoothConnected
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.orthogonal_kills_hyperplane.kronecker_dual_bridge
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.complex_points.zero_locus
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient_public.cubicHypersurface_isProjective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four
import TauCeti.Topology.Separation.Sigma
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_iso
@[expose] public section
open CategoryTheory AlgebraicTopology.Singular AlgebraicGeometry
open scoped BigOperators Manifold ContDiff

attribute [local instance 2000] ModuleCat.Algebra.instLinear
/-- Cup-product pairing `H⁶ × H² → ℂ` against the complex fundamental class is nondegenerate in `H⁶`. -/
@[blueprint "ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.orthogonal_kills_hyperplane.child3"]
theorem orthogonalKills_poincareNondegenerate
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
    let H2_C := X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2
    let H6_C := X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 6
    let CC := ModuleCat.of ℂ ℂ
    let cupC62 : H6_C → H2_C → X.singularCohomology CC ℂ CC 8 := fun w a ↦
      X.singularCup ℂ (MonoidalCategory.leftUnitor CC).inv (MonoidalCategory.leftUnitor CC).hom
        6 2 8 rfl w a
    ∀ w : H6_C, (∀ a : H2_C,
      (X.singularKronecker ℂ 8 (cupC62 w a)).hom fundamentalC = 0) → w = 0 := by
  intro _fourfold Y X _cp fundamental fundamentalC H2_C H6_C CC cupC62 w hw
  haveI : AlgebraicGeometry.Smooth Y.hom := hSmooth
  haveI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
    HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
  haveI : IsProjective Y.hom :=
    HodgeAtoms.cubicHypersurface_isProjective F hF hhom hSmooth
  haveI : AlgebraicGeometry.IsIntegral Y.left :=
    (HodgeAtoms.cubicHypersurface_isIntegral F hF hhom hSmooth).1
  have hfund_spec := Classical.choose_spec (ExistsUnique.exists (HodgeAtoms.integral_complex_fundamental_class 4 Y))
  obtain ⟨-, -, -, -, hnd⟩ := HodgeAtoms.topological_duality 4 Y
  obtain ⟨hT2, hCompact, hRealCharts, o, cY, hcY, hZ, hL, -⟩ := hnd 6 2 (by rfl)
  have hcY0 : cY = fundamental :=
    (HodgeAtoms.integral_complex_fundamental_class 4 Y).unique hcY hfund_spec
  rw [hcY0] at hZ
  have htrans : ∀ γ : X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 8,
      (((Iso.refl _).trans
        ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 8).mapIso
          (Classical.choose (betti_hc_cochain_comparison ℂ) X))).toLinearEquiv γ) =
        (HodgeAtoms.cochainModelComparison ℂ X 8).inv γ := by
    intro γ
    have hhom : (Classical.choose (betti_hc_cochain_comparison ℂ) X).hom =
        (bettiHcCochainIso ℂ X).hom :=
      HomologicalComplex.hom_ext _ _ fun j =>
        ModuleCat.hom_ext <| LinearMap.ext fun φ => by
          rw [(Classical.choose_spec (betti_hc_cochain_comparison ℂ)).1 X j φ]
          rfl
    show HomologicalComplex.homologyMap (Classical.choose (betti_hc_cochain_comparison ℂ) X).hom
          8 γ =
        HomologicalComplex.homologyMap (bettiHcCochainIso ℂ X).hom 8 γ
    rw [hhom]
  have hbridge : ∀ (γ : X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 8),
      (X.singularKronecker ℂ 8 γ).hom fundamentalC =
        AlgebraicTopology.Singular.cohomologyEquivDualHomology ℂ X 8
          (((Iso.refl _).trans
            ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 8).mapIso
              (Classical.choose (betti_hc_cochain_comparison ℂ) X))).toLinearEquiv
            γ) fundamentalC :=
    fun γ => by
      rw [kroneckerDualBridge ℂ X 8 γ fundamentalC, ← htrans γ]
  by_cases hw0 : w = 0
  · exact hw0
  · obtain ⟨β, hβ⟩ := hL w hw0
    rw [hZ] at hβ
    exact absurd (hw β) (by
      rw [hbridge (cupC62 w β)]
      exact hβ)

end
