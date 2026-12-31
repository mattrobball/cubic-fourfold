module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.orthogonal_kills_hyperplane.kronecker_dual_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_iso
import TauCeti.Topology.Separation.Sigma

public section

open CategoryTheory AlgebraicTopology.Singular AlgebraicGeometry
open scoped Manifold ContDiff

namespace HodgeAtoms.SmoothCubicEquation

variable (F : SmoothCubicEquation)

/-- A class in the middle cohomology of a smooth cubic fourfold whose cup product with every class
of the middle degree vanishes on the complex fundamental class is zero. -/
@[blueprint "nl_middle_nondegenerate"]
theorem eq_zero_of_cup_fundamentalClass
    (w : (TopCat.of F.Points).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 4)
    (hw : ∀ a : (TopCat.of F.Points).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) 4,
      ((TopCat.of F.Points).singularKronecker ℂ 8
        ((TopCat.of F.Points).singularCup ℂ
          (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
          (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom 4 4 8 rfl w a)).hom
        (integralToComplexHomology F.Points 8 (Classical.choose (ExistsUnique.exists
          (integral_complex_fundamental_class 4 F.hypersurface)))) = 0) :
    w = 0 := by
  have : SecondCountableTopology F.Points :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ) F.Points
  have hfund_spec := Classical.choose_spec (ExistsUnique.exists
    (integral_complex_fundamental_class 4 F.hypersurface))
  obtain ⟨-, -, -, -, hnd⟩ := topological_duality 4 F.hypersurface
  obtain ⟨hT2, hCompact, hRealCharts, o, cY, hcY, hZ, hL, -⟩ := hnd 4 4 (by rfl)
  have hcY0 : cY = Classical.choose (ExistsUnique.exists
      (integral_complex_fundamental_class 4 F.hypersurface)) :=
    (integral_complex_fundamental_class 4 F.hypersurface).unique hcY hfund_spec
  rw [hcY0] at hZ
  have htrans : ∀ γ : (TopCat.of F.Points).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) 8,
      (((Iso.refl _).trans
        ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 8).mapIso
          (Classical.choose (betti_hc_cochain_comparison ℂ) (TopCat.of F.Points)))).toLinearEquiv
            γ) = (cochainModelComparison ℂ (TopCat.of F.Points) 8).inv γ := by
    intro γ
    have hhom : (Classical.choose (betti_hc_cochain_comparison ℂ) (TopCat.of F.Points)).hom =
        (bettiHcCochainIso ℂ (TopCat.of F.Points)).hom :=
      HomologicalComplex.hom_ext _ _ fun j =>
        ModuleCat.hom_ext <| LinearMap.ext fun φ => by
          rw [(Classical.choose_spec (betti_hc_cochain_comparison ℂ)).1 (TopCat.of F.Points) j φ]
          rfl
    show HomologicalComplex.homologyMap
          (Classical.choose (betti_hc_cochain_comparison ℂ) (TopCat.of F.Points)).hom 8 γ =
        HomologicalComplex.homologyMap (bettiHcCochainIso ℂ (TopCat.of F.Points)).hom 8 γ
    rw [hhom]
  have hbridge : ∀ γ : (TopCat.of F.Points).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) 8,
      ((TopCat.of F.Points).singularKronecker ℂ 8 γ).hom
          (integralToComplexHomology F.Points 8 (Classical.choose (ExistsUnique.exists
            (integral_complex_fundamental_class 4 F.hypersurface)))) =
        cohomologyEquivDualHomology ℂ (TopCat.of F.Points) 8
          (((Iso.refl _).trans
            ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 8).mapIso
              (Classical.choose (betti_hc_cochain_comparison ℂ) (TopCat.of F.Points)))).toLinearEquiv
            γ)
          (integralToComplexHomology F.Points 8 (Classical.choose (ExistsUnique.exists
            (integral_complex_fundamental_class 4 F.hypersurface)))) :=
    fun γ => by
      rw [kroneckerDualBridge ℂ (TopCat.of F.Points) 8 γ, ← htrans γ]
  by_contra hw0
  obtain ⟨β, hβ⟩ := hL w hw0
  rw [hZ] at hβ
  exact hβ ((hbridge _).symm.trans (hw β))

end HodgeAtoms.SmoothCubicEquation
