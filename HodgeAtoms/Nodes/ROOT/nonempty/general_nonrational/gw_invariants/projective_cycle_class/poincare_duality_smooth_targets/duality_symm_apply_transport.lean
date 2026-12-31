module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.child2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_cycle_transport_of_iso.complex_point_rational_cap
public import Other.AlgebraicGeometry.ComplexPoint.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.pure_cap_fin_one_transport
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_cycle_transport_of_iso.analytic_presentation_cap_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class.api

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint AlgebraicTopology AlgebraicTopology.Singular
  CategoryTheory
open scoped DirectSum Manifold ContDiff

namespace HodgeAtoms

local notation "betti" =>
  TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)

/-- Transport of the duality inverse to the complex-oriented cap product along an
analytic presentation of a smooth projective complex variety. -/
theorem smoothProjectivePoincareDuality_symm_apply_transport
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left] [IsProjective X.hom]
    (m : ℕ) [SmoothOfRelativeDimension m X.hom] (k : ℕ) (hk : k ≤ m)
    (β : (TopCat.of (ComplexPoint X)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * m - 2 * k))
    (n : ℕ) (dim : Fin 1 → ℕ) (hdim : ∀ a, dim a = m)
    (A : Set (Projectivization ℂ (Fin (n + 1) → ℂ)))
    (S : Fin 1 → Set (Projectivization ℂ (Fin (n + 1) → ℂ))) (hS : ∀ a, S a ⊆ A)
    [TopologicalSpace (Projectivization ℂ (Fin (n + 1) → ℂ))]
    (hT2 : ∀ a, T2Space (S a)) (hChart : ∀ a, ChartedSpace (Fin (2 * dim a) → ℝ) (S a))
    (hCompact : ∀ a, CompactSpace (S a))
    (o : ∀ a, @TauCeti.HomologicalOrientation (S a) (Fin (2 * dim a) → ℝ)
      inferInstance (hT2 a) inferInstance inferInstance inferInstance (hChart a) (2 * dim a))
    (eTop : TopCat.of (ComplexPoint X) ≅ TopCat.of A)
    (PD : Homology ℚ (TopCat.of A) (2 * k) ≃ₗ[ℚ]
      (betti (2 * m - 2 * k)).obj (Opposite.op (TopCat.of A)))
    (hPD : PD.symm.toLinearMap =
      Nodes.rationalPureCap n 1 dim A S hS hT2 hChart hCompact o m hdim k hk)
    (hom : ((singularHomologyFunctor (ModuleCat.{0} ℚ) (2 * k)).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of (ComplexPoint X)) ≅
      ((singularHomologyFunctor (ModuleCat.{0} ℚ) (2 * k)).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of A))
    (coh : (betti (2 * m - 2 * k)).obj (Opposite.op (TopCat.of A)) ≅
      (betti (2 * m - 2 * k)).obj (Opposite.op (TopCat.of (ComplexPoint X))))
    (hHom : hom = ((singularHomologyFunctor (ModuleCat.{0} ℚ) (2 * k)).obj
      (ModuleCat.of ℚ ℚ)).mapIso eTop)
    (hCoh : coh = (betti (2 * m - 2 * k)).mapIso eTop.op)
    (Y : Over (Spec (CommRingCat.of ℂ))) [IsIntegral Y.left] [IsProjective Y.hom]
    [SmoothOfRelativeDimension (dim 0) Y.hom]
    (eOver : Y ≅ X)
    (a : TopCat.of (ComplexPoint Y) ≅ TopCat.of (S 0))
    (eSet : ↥(S 0) ≃ₜ ↥A)
    (hInc : (TopCat.ofHom ⟨fun z : S 0 => ⟨z.val, hS 0 z.property⟩,
        Continuous.subtype_mk continuous_subtypeVal _⟩ :
        TopCat.of (S 0) ⟶ TopCat.of A) = (TopCat.isoOfHomeo eSet).hom)
    (heTop : eTop = (complexAnalytification.mapIso eOver).symm ≪≫ a ≪≫
      TopCat.isoOfHomeo eSet)
    (hPresentation : homologyMap ℚ (2 * dim 0) a.hom (rationalFundamentalClass (dim 0) Y) =
      @coefficientFundamentalClass ℚ _ (2 * dim 0) (S 0) _ (hT2 0) (hChart 0) (hCompact 0)
        (o 0))
    (hChartW : ChartedSpace (Fin (2 * m) → ℝ) (ComplexPoint X))
    (oW : letI := hChartW
      TauCeti.HomologicalOrientation (ComplexPoint X) (Fin (2 * m) → ℝ) (2 * m))
    (hLocal : letI := hChartW
      ∀ (x : ComplexPoint X) (φ : OpenPartialHomeomorph (ComplexPoint X) (Fin m → ℂ)),
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin m → ℂ) ω (ComplexPoint X) →
      ∀ hx : x ∈ φ.source,
        (relativeHomologyProjection ℤ (pointComplementPair x) (2 * m)).hom
          ((TauCeti.uliftIntHomologyIso (TopCat.of (ComplexPoint X)) (2 * m)).hom
            (oW.fundamentalClass (Module.finrank_fin_fun ℝ))) =
          chartLocalClass m φ x hx)
    (hCapX : complexPointRationalCap X m k hk =
      letI := hChartW
      Nodes.rationalCapWithFundamentalClass (2 * m) (ComplexPoint X) oW
        (2 * m - 2 * k) (2 * k) (Nat.sub_add_cancel (Nat.mul_le_mul_left 2 hk))) :
    (hom.toLinearEquiv.trans (PD.trans coh.toLinearEquiv)).symm β =
      complexPointRationalCap X m k hk β := by
  have hComp : (TopCat.ofHom ⟨fun z : S 0 => ⟨z.val, hS 0 z.property⟩,
      Continuous.subtype_mk continuous_subtypeVal _⟩ :
      TopCat.of (S 0) ⟶ TopCat.of A) ≫ eTop.inv =
      a.inv ≫ complexAnalytification.map eOver.hom := by
    have hmap : (complexAnalytification.mapIso eOver).symm.inv =
        complexAnalytification.map eOver.hom := rfl
    have h1 : eTop.inv =
        ((TopCat.isoOfHomeo eSet).inv ≫ a.inv ≫
          (complexAnalytification.mapIso eOver).symm.inv :
          TopCat.of A ⟶ TopCat.of (ComplexPoint X)) :=
      (congrArg Iso.inv heTop).trans
        ((Iso.trans_inv _ _).trans
          (congrArg (fun g => g ≫ (complexAnalytification.mapIso eOver).symm.inv)
            (Iso.trans_inv _ _)))
    rw [hInc, h1, hmap]
    simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    rfl
  rw [hHom, hCoh, hCapX]
  have hInv := Nodes.rationalPureCap_fin_one_transport n dim A S hS hT2 hChart hCompact o m
    hdim k hk eTop PD hPD
  have h2 := LinearMap.congr_fun hInv β
  simp only [LinearEquiv.coe_toLinearMap, LinearMap.comp_apply] at h2
  refine Eq.trans h2 ?_
  rw [hComp]
  exact LinearMap.congr_fun
    (@rationalCap_analytic_presentation_transport (dim 0) m (hdim 0) Y X _ _ _ _ _ _
      eOver (S 0) _ (hT2 0) (hChart 0) (hCompact 0) (o 0) a hPresentation
      (2 * m - 2 * k) (2 * k)
      (by rw [hdim 0]; exact Nat.sub_add_cancel (Nat.mul_le_mul_left 2 hk))
      hChartW oW hLocal) β

end HodgeAtoms
