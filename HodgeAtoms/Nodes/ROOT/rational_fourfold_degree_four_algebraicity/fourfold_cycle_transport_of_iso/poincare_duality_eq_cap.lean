module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_cycle_transport_of_iso.complex_point_rational_cap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_cycle_transport_of_iso.complex_point_rational_cap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.duality_symm_apply_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
import Hironaka.Algebra.Proj.BaseChange
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint AlgebraicTopology AlgebraicTopology.Singular
  CategoryTheory

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- On the complex points of a smooth projective complex variety, the chosen Poincaré duality
is inverse to the complex-oriented rational cap product. -/
@[blueprint "smooth_projective_poincare_duality_eq_cap"]
theorem smoothProjectivePoincareDuality_eq_cap
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left] [IsProjective X.hom]
    (m : ℕ) [SmoothOfRelativeDimension m X.hom] (k : ℕ) (hk : k ≤ m) :
    (smoothProjectivePoincareDuality X m k hk).symm.toLinearMap =
      complexPointRationalCap X m k hk := by
  apply LinearMap.ext
  intro β
  change (smoothProjectivePoincareDuality X m k hk).symm β = _
  delta smoothProjectivePoincareDuality
  extract_lets P n σ square terminalIso hpb ambient i hi C hC hinj hcomp hsurj U eU heU dim hdim
    hcover hd eOver eSet
  let top : TopologicalSpace (Projectivization ℂ (Fin (n + 1) → ℂ)) :=
    TopologicalSpace.coinduced (Projectivization.mk' ℂ) inferInstance
  let A : Set (Projectivization ℂ (Fin (n + 1) → ℂ)) := projectiveComplexPoints n i
  let S : Fin 1 → Set (Projectivization ℂ (Fin (n + 1) → ℂ)) :=
    fun a => projectiveComplexPoints n ((U a).ι ≫ i)
  let Y : Over (Spec (CommRingCat.of ℂ)) := Over.mk ((U 0).ι ≫ i ≫ Proj.projToSpec σ ℂ)
  have hS : ∀ a, S a ⊆ A := by
    intro a
    obtain rfl : a = 0 := Subsingleton.elim _ _
    exact le_of_eq hcover
  let eSet' : S 0 ≃ₜ A := eSet
  have key : ∀ (hT2 : ∀ a, T2Space (S a))
      (hChart : ∀ a, ChartedSpace (Fin (2 * dim a) → ℝ) (S a))
      (hCompact : ∀ a, CompactSpace (S a))
      (o : ∀ a, @TauCeti.HomologicalOrientation (S a) (Fin (2 * dim a) → ℝ)
        inferInstance (hT2 a) inferInstance inferInstance inferInstance (hChart a) (2 * dim a))
      (e : ComplexPoint Y ≃ₜ S 0)
      (_ : IsIntegral Y.left) (_ : IsProjective Y.hom)
      (_ : SmoothOfRelativeDimension (dim 0) Y.hom)
      (_ : homologyMap ℚ (2 * dim 0) (TopCat.ofHom ⟨⇑e, e.continuous⟩)
          (rationalFundamentalClass (dim 0) Y) =
        @coefficientFundamentalClass ℚ _ (2 * dim 0) (S 0) _ (hT2 0) (hChart 0) (hCompact 0)
          (o 0))
      (PD : Homology ℚ (TopCat.of A) (2 * k) ≃ₗ[ℚ]
        (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)
          (2 * m - 2 * k)).obj (Opposite.op (TopCat.of A)))
      (_ : PD.symm.toLinearMap =
        Nodes.rationalPureCap n 1 dim A S hS hT2 hChart hCompact o m hdim k hk),
      ((((singularHomologyFunctor (ModuleCat.{0} ℚ) (2 * k)).obj (ModuleCat.of ℚ ℚ)).mapIso
          ((complexAnalytification.mapIso eOver).symm ≪≫ TopCat.isoOfHomeo (X := TopCat.of (ComplexPoint Y)) (Y := TopCat.of (S 0)) e ≪≫
            TopCat.isoOfHomeo (X := TopCat.of (S 0)) (Y := TopCat.of A) eSet')).toLinearEquiv.trans
        (PD.trans ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ
          (ModuleCat.of ℚ ℚ) (2 * m - 2 * k)).mapIso
          ((complexAnalytification.mapIso eOver).symm ≪≫ TopCat.isoOfHomeo (X := TopCat.of (ComplexPoint Y)) (Y := TopCat.of (S 0)) e ≪≫
            TopCat.isoOfHomeo (X := TopCat.of (S 0)) (Y := TopCat.of A) eSet').op).toLinearEquiv)).symm β =
        complexPointRationalCap X m k hk β := by
    intro hT2 hChart hCompact o e _ _ _ hPres PD hPD
    let ori := complexChartTauOrientation m (ComplexPoint X)
    have hInc : (TopCat.ofHom ⟨fun z : S 0 => ⟨z.val, hS 0 z.property⟩,
        Continuous.subtype_mk continuous_subtypeVal _⟩ :
        TopCat.of (S 0) ⟶ TopCat.of A) = (TopCat.isoOfHomeo eSet').hom := by
      apply TopCat.ext
      intro z
      apply Subtype.ext
      rfl
    exact smoothProjectivePoincareDuality_symm_apply_transport X m k hk β n dim hdim A S hS
      hT2 hChart hCompact o _ PD hPD _ _ rfl rfl Y eOver
      (TopCat.isoOfHomeo (X := TopCat.of (ComplexPoint Y)) (Y := TopCat.of (S 0)) e) eSet' hInc rfl
      hPres ori.choose ori.choose_spec.choose ori.choose_spec.choose_spec
      (complexPointRationalCap_eq X m k hk)
  let hDual := hd.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  have hY : IsIntegral Y.left ∧ IsProjective Y.hom ∧
      SmoothOfRelativeDimension (dim 0) Y.hom := by
    have : IsClosedImmersion P.immersion := P.isClosedImmersion
    have : IsClosedImmersion i :=
      @AlgebraicGeometry.IsClosedImmersion.comp _ _ _ P.immersion ambient.inv P.isClosedImmersion
        (@AlgebraicGeometry.IsClosedImmersion.instOfIsIsoScheme _ _ ambient.inv inferInstance)
    have : Smooth (i ≫ Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ 0)))) := by
      rw [← Proj.projToSpec, hi]
      exact SmoothOfRelativeDimension.smooth m X.hom
    have hs := (Nodes.component_smooth_relative_dimension n X.left i 1 C hC hinj hcomp hsurj
      0).choose_spec
    exact ⟨hs.2.2.1, hs.2.2.2, hs.2.1⟩
  have := hY.1
  have := hY.2.1
  have := hY.2.2
  have hPres := (congrArg _ (rationalFundamentalClass_eq_analytic_orientation (dim 0) Y)).trans
    (hDual.2.1 0)
  exact key hd.choose hd.choose_spec.choose hd.choose_spec.choose_spec.choose
    hd.choose_spec.choose_spec.choose_spec.choose
    (hd.choose_spec.choose_spec.choose_spec.choose_spec.choose 0) hY.1 hY.2.1 hY.2.2 hPres _
    (((hDual.2.2.2 m hdim).2 k hk).2.choose_spec)

end HodgeAtoms
