module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.child1.api
import HodgeAtoms.Nodes.«def».concept.poincare_dual.child2.api.coefficient_fundamental_class_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class.api

public section

open scoped Manifold ContDiff

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint AlgebraicTopology.Singular CategoryTheory

namespace HodgeAtoms

local notation "betti" =>
  TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)

/-- The inverse of an orientation-normalized analytic presentation, followed by analytification
of a scheme isomorphism, transports the cap with the presentation's fundamental class. -/
@[blueprint "rational_cap_analytic_presentation_transport"]
theorem rationalCap_analytic_presentation_transport
    (d m : ℕ) (hd : d = m) (V W : Over (Spec (CommRingCat.of ℂ)))
    [IsIntegral V.left] [IsIntegral W.left] [IsProjective V.hom] [IsProjective W.hom]
    [SmoothOfRelativeDimension d V.hom] [SmoothOfRelativeDimension m W.hom]
    (e : V ≅ W)
    (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Fin (2 * d) → ℝ) M] [CompactSpace M]
    (o : TauCeti.HomologicalOrientation M (Fin (2 * d) → ℝ) (2 * d))
    (a : TopCat.of (ComplexPoint V) ≅ TopCat.of M)
    (h : homologyMap ℚ (2 * d) a.hom (rationalFundamentalClass d V) =
      coefficientFundamentalClass ℚ (2 * d) M o)
    (p q : ℕ) (hpq : p + q = 2 * d)
    (hChartW : ChartedSpace (Fin (2 * m) → ℝ) (ComplexPoint W))
    (oW : letI := hChartW
      TauCeti.HomologicalOrientation (ComplexPoint W) (Fin (2 * m) → ℝ) (2 * m))
    (hLocal : letI := hChartW
      ∀ (x : ComplexPoint W) (φ : OpenPartialHomeomorph (ComplexPoint W) (Fin m → ℂ)),
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin m → ℂ) ω (ComplexPoint W) →
      ∀ hx : x ∈ φ.source,
        (relativeHomologyProjection ℤ (pointComplementPair x) (2 * m)).hom
          ((TauCeti.uliftIntHomologyIso (TopCat.of (ComplexPoint W)) (2 * m)).hom
            (oW.fundamentalClass (Module.finrank_fin_fun ℝ))) = chartLocalClass m φ x hx) :
    letI := hChartW
    let f := a.inv ≫ complexAnalytification.map e.hom
    (homologyMap ℚ q f).comp
      ((Nodes.rationalCapWithFundamentalClass (2 * d) M o p q hpq).comp
        ((betti p).map f.op).hom) =
      Nodes.rationalCapWithFundamentalClass (2 * m) (ComplexPoint W) oW
        p q (by simpa only [hd] using hpq) := by
  subst d
  intro f
  letI := hChartW
  have hW : coefficientFundamentalClass ℚ (2 * m) (ComplexPoint W) oW =
      rationalFundamentalClass m W := by
    rw [coefficientFundamentalClass_value, rationalFundamentalClass_eq_analytic_orientation]
    congr 1
    exact ExistsUnique.unique (analytic_manifold_orientation_fundamental_class m W).2.2.2
      hLocal (Classical.choose_spec (ExistsUnique.exists
        (analytic_manifold_orientation_fundamental_class m W).2.2.2))
  have hFund : homologyMap ℚ (2 * m) f (coefficientFundamentalClass ℚ (2 * m) M o) =
      coefficientFundamentalClass ℚ (2 * m) (ComplexPoint W) oW := by
    rw [← h, hW]
    change homologyMap ℚ (2 * m) (a.inv ≫ complexAnalytification.map e.hom)
      (homologyMap ℚ (2 * m) a.hom (rationalFundamentalClass m V)) = _
    have ha : a.hom ≫ (a.inv ≫ complexAnalytification.map e.hom) =
        complexAnalytification.map e.hom := a.hom_inv_id_assoc _
    rw [← LinearMap.comp_apply, ← homologyMap_comp, ha]
    exact rationalFundamentalClass_map_iso m V W e
  apply LinearMap.ext
  intro α
  simp only [LinearMap.comp_apply]
  exact Nodes.rationalCapWithFundamentalClass_naturality (2 * m) M (ComplexPoint W)
    o oW p q hpq f hFund α

end HodgeAtoms
