module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.betti_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.«def».iritani.master_center_branch_transform
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambda_phase
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots

public import HodgeAtoms.Nodes.«def».iritani.initial_slice_columns

public import HodgeAtoms.Nodes.«def».iritani.iritani_base_euler_series
import HodgeAtoms.Nodes.«def».iritani.initial_slice_columns.base_columns_exist
import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.rational_hodge_classes_fixed.fixed_subspace.abstract_complex_fixed_subspace.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.origin_hodge_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.initial_comparison_equivariant.base_component_equivariant.base_coordinate_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.initial_comparison_equivariant.base_component_equivariant.base_series_equivariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.initial_comparison_equivariant.base_component_equivariant.columns_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.initial_comparison_equivariant.base_component_equivariant.push_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.initial_comparison_equivariant.base_component_equivariant.raw_product

public noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicTopology.Singular
open HodgeAtoms.TwistInvariance
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj DirectSum TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring (AmpleRealDivisorClass)
open scoped Classical

namespace HodgeAtoms

set_option cleanup.letToHave false

local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- Every ramified and loop coefficient of the normalized base column on the lifted slice intertwines the geometric Hodge action. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.initial_comparison_equivariant.base_component_equivariant"]
theorem initialBaseColumnEquivariant
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (n r : ℕ) [SmoothOfRelativeDimension n X.over.hom]
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)]
    (hr : 2 ≤ r) (hrn : r ≤ n)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    (ampleW : AmpleRealDivisorClass (masterBlowupCentre X.over I).blowUp)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ d, Module.Basis (ιX d) ℂ ((TopCat.of (ComplexPoint X.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d))
    (bZ : ∀ d, Module.Basis (ιZ d) ℂ ((TopCat.of (ComplexPoint
      (Over.mk (I.subschemeι ≫ X.over.hom)))).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d))
    (unitX : ∃ i, bX 0 i = (TopCat.of (ComplexPoint X.over)).singularCohomologyZeroOne (k := ℂ))
    (unitZ : ∃ i, bZ 0 i = (TopCat.of (ComplexPoint
      (Over.mk (I.subschemeι ≫ X.over.hom)))).singularCohomologyZeroOne (k := ℂ))
    {N : ℕ} (frame : MasterEquivariantFrame X I g N)
    (one : Fin N) (hOne : frame.basis one = 1) :
    let cn := masterCenterNormalData X I r hr codimension
    let YB := Over.mk (I.blowUpπ ≫ X.over.hom)
    letI : IsProjective X.over.hom := X.projective
    letI : SmoothOfRelativeDimension n YB.hom :=
      smoothOfRelativeDimension_blowUpπ_comp X.over.hom n r I hrn
    letI : Smooth YB.hom := SmoothOfRelativeDimension.smooth (n := n) (f := YB.hom)
    letI : IsProjective YB.hom :=
      cn.2.2.2.2.2.2.2.2.2.2.2.1
    let HB := smoothProjectiveBettiHodgeStructure YB
    let VB := ⨁ d : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint YB)) d : Type)
    letI : FiniteDimensional ℚ VB := (componentwiseBettiHodgeFacts YB).1
    let fixed := Offline.hodgeGroupComplexFixedSubspace VB HB
    let dec := blowupDecompositionMap X.over.hom n r I hr hrn
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let decX := dec ∘ₗ LinearMap.inl ℚ _ _
    let embedX (v : HX) :=
      decX.baseChange ℂ ((eulerBettiComparison X).symm
        ((complexBettiToTauCeti (TopCat.of (ComplexPoint X.over))).symm v))
    let YZ := Over.mk (I.subschemeι ≫ X.over.hom)
    let TC := TopCat.of (ComplexPoint cn.1.over)
    let TZ := TopCat.of (ComplexPoint YZ)
    let VC := ⨁ d : ℕ, (Cohomology ℚ TC d : Type)
    let VZ := ⨁ d : ℕ, (Cohomology ℚ TZ d : Type)
    let isoZ : TZ ⟶ TC := TopCat.ofHom (Point.continuousMap cn.2.1.inv)
    let pullZ : VC →ₗ[ℚ] VZ := DirectSum.lmap fun d => cohomologyMap ℚ d isoZ
    let decZ (l : Fin (r - 1)) :=
      dec ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.single ℚ _ l ∘ₗ pullZ
    let HC := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
    let embedZ (l : Fin (r - 1)) (v : HC) :=
      (decZ l).baseChange ℂ ((eulerBettiComparison cn.1).symm ((complexBettiToTauCeti TC).symm v))
    let hj (j : Fin (r - 1)) : HC :=
      ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
        (masterCenterBranchShift X I r hr codimension j)
    let unitShift (j : Fin (r - 1)) : HC := (((r : ℂ) - 1) * lambdaPhase r j.val) • (1 : HC)
    let factors := MasterFourierParameterSpace X I r hr codimension g
      (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ))
    let normalized (P : factors) :=
      GeometricFourierUnitFactorization X I r hr codimension g N frame.basis one frame.degree P
    let K := (Σ d, ιX d) ⊕ (Σ d, Fin (r - 1) × ιZ d)
    let basisClass : K → ℂ ⊗[ℚ] VB := Sum.elim
      (fun i => embedX (DirectSum.of _ i.1 (bX i.1 i.2)))
      (fun i => embedZ i.2.1 (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
        (DirectSum.of _ i.1 (bZ i.1 i.2.2))))
    let decCoord (v : K →₀ ℂ) := v.sum fun i a => a • basisClass i
    let exactCols (P : factors) := IritaniInitialSliceColumns X I r hr codimension g ampleW h bX bZ
      (unitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))
      (unitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _)) frame P
    let action := hodgeGroupComplexPointActionHom VB HB
    ∀ (P : factors), normalized P →
      (∃ B C, exactCols P B C) ∧
      ∀ B C, exactCols P B C →
        let FC := ComplexPoint cn.1.over
        let N := cn.2.2.2.2.2.2.1
        let c := algebraicBundleChernClass cn.1.over r N ℂ
        let e (ν : ℕ) : Polynomial HC :=
          ∑ i : Fin (r + 1),
            Polynomial.C (c (i.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))) *
              ((-(ν : ℂ)) • (Polynomial.X : Polynomial HC)) ^ (r - i.val)
        letI : IsProjective X.over.hom := X.projective
        letI : IsProjective YZ.hom :=
          closedSubscheme_isProjective ℂ X.over.hom I.subschemeι
        letI : SmoothOfRelativeDimension (n - r) YZ.hom := inferInstanceAs (SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom))
        letI : T2Space (ComplexPoint X.over) := IsProjective.complexPoint_t2Space
        letI : T2Space (ComplexPoint YZ) := IsProjective.complexPoint_t2Space
        letI : CompactSpace (ComplexPoint X.over) := IsProjective.complexPoint_compactSpace
        letI : CompactSpace (ComplexPoint YZ) := IsProjective.complexPoint_compactSpace
        letI := complexChartRealCharts n (ComplexPoint X.over)
        letI := complexChartRealCharts (n - r) (ComplexPoint YZ)
        let oX := complexChartTauOrientationData n (ComplexPoint X.over)
        let oZ := complexChartTauOrientationData (n - r) (ComplexPoint YZ)
        let inclusion : YZ ⟶ X.over := Over.homMk I.subschemeι rfl
        let push (v : HC) : HX :=
          let a := ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv) v
          ∑ d ∈ a.support, DirectSum.of _ (d + 2 * r)
            (bettiOrientedGysinPushforward ℂ (2 * (n - r)) (2 * n)
              (ComplexPoint YZ) (ComplexPoint X.over) oZ oX (TopCat.ofHom (Point.continuousMap inclusion))
              d (d + 2 * r) (by omega) (a d))
        let τ (k : ℤ) := P.source.primary ((-k) • qExponent _) 0
        let E := iritaniBaseEulerSeries X I n r hr hrn codimension
        let U : PowerSeries (LaurentPolynomial HX) := PowerSeries.mk fun k : ℕ =>
          LaurentPolynomial.C (τ k) * LaurentPolynomial.T (-1)
        let expQ (u : PowerSeries (LaurentPolynomial HX)) : PowerSeries (LaurentPolynomial HX) :=
          PowerSeries.mk fun k : ℕ => ∑ i ∈ Finset.range (k + 1),
            (i.factorial : ℂ)⁻¹ • PowerSeries.coeff k (u ^ i)
        let stride : ℤ := if Even r then 1 else 2
        let s := stride * ((r : ℤ) - 1)
        let raw : K → PowerSeries (LaurentPolynomial HX) := Sum.elim
          (fun i => E * PowerSeries.C (LaurentPolynomial.C (DirectSum.of _ i.1 (bX i.1 i.2))))
          (fun i => PowerSeries.mk fun k : ℕ =>
            if k = 0 then 0 else
              let beta := ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
                (DirectSum.of _ i.1 (bZ i.1 i.2.2))
              let l := i.2.1.val
              let insertion : Polynomial HC := ((-1 : ℂ) ^ l) •
                (Polynomial.C beta * ((k : ℂ) • (Polynomial.X : Polynomial HC)) ^ (l + 1))
              let product := ((List.range (k - 1)).map fun t => e (t + 1)).prod * insertion
              ∑ m ∈ product.support,
                LaurentPolynomial.C ((k.factorial : ℂ)⁻¹ • push (product.coeff m)) *
                  LaurentPolynomial.T ((m : ℤ) - k))
        (∀ i k, Polynomial.toLaurent (B i k) =
          if 0 ≤ k ∧ s ∣ k then PowerSeries.coeff (k / s).toNat (expQ (-U) * raw i) else 0) ∧
        ∀ p (v v' : K →₀ ℂ), action p (decCoord v) = decCoord v' → ∀ (k : ℤ) (m : ℕ),
          let base (v : K →₀ ℂ) := v.sum fun i a => a • (B i k).coeff m
          action p (embedX (base v)) = embedX (base v') := by
  intro cn YB
  letI : IsProjective X.over.hom := X.projective
  letI : SmoothOfRelativeDimension n YB.hom :=
    smoothOfRelativeDimension_blowUpπ_comp X.over.hom n r I hrn
  letI : Smooth YB.hom := SmoothOfRelativeDimension.smooth (n := n) (f := YB.hom)
  letI : IsProjective YB.hom := cn.2.2.2.2.2.2.2.2.2.2.2.1
  intro HB VB
  letI : FiniteDimensional ℚ VB := (componentwiseBettiHodgeFacts YB).1
  intro fixed dec HX decX embedX YZ TC TZ VC VZ isoZ pullZ decZ HC embedZ hj unitShift
    factors normalized K basisClass decCoord exactCols action P hP
  refine ⟨iritaniInitialSliceColumns_exists X I r hr codimension g h ampleW bX bZ unitX unitZ
    frame one hOne P hP, ?_⟩
  intro B C hBC
  letI : IsProjective YZ.hom := closedSubscheme_isProjective ℂ X.over.hom I.subschemeι
  letI : SmoothOfRelativeDimension (n - r) YZ.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom))
  letI : SmoothOfRelativeDimension (n - r) cn.1.over.hom := by
    change SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)
    infer_instance
  letI := complexChartRealCharts n (ComplexPoint X.over)
  letI := complexChartRealCharts (n - r) (ComplexPoint cn.1.over)
  intro FC Nb c e oX oZ inclusion push τ E U expQ stride s raw
  have formula := initialBaseColumns_formula X I n r hr hrn codimension g h ampleW bX bZ unitX unitZ
    frame one hOne P hP B C hBC
  refine ⟨formula, ?_⟩
  intro p v v' hv k m base
  obtain ⟨σX, σ, hσX, hpush, hchern, hσ⟩ := baseHodgeActionAlgEquiv X I n r hr hrn codimension p
  let iotaTop : TopCat.of (ComplexPoint cn.1.over) ⟶ TopCat.of (ComplexPoint X.over) :=
    TopCat.ofHom (Point.continuousMap (cn.2.1.hom ≫ Over.homMk I.subschemeι rfl))
  let oX' := complexChartTauOrientationData n (ComplexPoint X.over)
  let oZ' := complexChartTauOrientationData (n - r) (ComplexPoint cn.1.over)
  let gysOrd : HC →ₗ[ℂ] HX :=
    DirectSum.toModule ℂ ℕ _ fun k =>
      (DirectSum.lof ℂ ℕ _ (k + 2 * r)).comp
        (bettiOrientedGysinPushforward ℂ (2 * (n - r)) (2 * n)
          (ComplexPoint cn.1.over) (ComplexPoint X.over) oZ' oX' iotaTop k (k + 2 * r) (by omega))
  let ch (i : Fin (r + 1)) : HC := c (i.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))
  let prod (k : ℕ) := ((List.range (k - 1)).map fun t => e (t + 1)).prod
  let bX' (i : Σ d, ιX d) : HX := DirectSum.of _ i.1 (bX i.1 i.2)
  let bZ' (i : Σ d, Fin (r - 1) × ιZ d) : HC :=
    ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom) (DirectSum.of _ i.1 (bZ i.1 i.2.2))
  have hp : push = gysOrd := basePush_eq_gysinTotal X I n r hr hrn codimension
  have hE : E = _ := iritaniBaseEulerSeries_eq_gysinTotal X I n r hr hrn codimension
  -- the decomposition as an isomorphism, and its two kinds of coordinates
  let TX := TopCat.of (ComplexPoint X.over)
  let VX := ⨁ d : ℕ, (Cohomology ℚ TX d : Type)
  let ex : (ℂ ⊗[ℚ] VX) ≃ₗ[ℂ] HX := (eulerBettiComparison X).trans (complexBettiToTauCeti TX)
  let ez : (ℂ ⊗[ℚ] VZ) ≃ₗ[ℂ] HC := (eulerBettiComparison cn.1).trans (complexBettiToTauCeti TC)
  have hfrom : pullZ = LinearMap.id := by
    have hid : isoZ = 𝟙 TZ := (masterCenterNormalData_inducedTopCat_id X I r hr codimension).1
    have hc : ∀ d, cohomologyMap ℚ d isoZ = LinearMap.id := fun d => by
      rw [hid]
      exact cohomologyMap_id ℚ _ d
    simp only [pullZ, hc]
    exact DirectSum.lmap_id
  let De := LinearEquiv.ofBijective dec (blowupHodgeAction X.over.hom n r I hr hrn).1
  let iz (a : Fin (r - 1)) :=
    (De.toLinearMap ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.single ℚ (fun _ => VZ) a).baseChange ℂ
  have hez (a : Fin (r - 1)) (x : HC) : embedZ a x = iz a (ez.symm x) := by
    unfold embedZ decZ
    rw [hfrom]
    rfl
  have hZ (a : Fin (r - 1)) (x : HC) :
      action p (iz a (ez.symm x)) = iz a (ez.symm (σ x)) := by
    rw [← hez, ← hez]
    exact hσ a x
  have hbasis : basisClass = Sum.elim (fun i => embedX (bX' i))
      (fun i => iz i.2.1 (ez.symm (bZ' i))) := by
    funext i
    rcases i with i | i
    · rfl
    · exact hez _ _
  have hv' : action p (v.sum fun i a => a • Sum.elim (fun i => embedX (bX' i))
      (fun i => iz i.2.1 (ez.symm (bZ' i))) i) = v'.sum fun i a => a • Sum.elim
        (fun i => embedX (bX' i)) (fun i => iz i.2.1 (ez.symm (bZ' i))) i := by
    rw [← hbasis]
    exact hv
  obtain ⟨hx, hz⟩ := baseCoordinates_of_decomposition_action De ex ez (action p)
    σX.toLinearEquiv σ.toLinearEquiv (fun i : Σ d, Fin (r - 1) × ιZ d => i.2.1) bX' bZ'
    hσX hZ v v' hv'
  -- the Chern classes and the primary shifts are fixed
  have hch (i : Fin (r + 1)) : σ (ch i) = ch i := by
    rcases Fin.eq_zero_or_eq_succ i with h0 | ⟨j, rfl⟩
    · have hc0 : ch i = 1 := by
        rw [h0]
        have heq := algebraicBundleChernClass_eq cn.1.over r cn.2.2.2.2.2.2.1
          (exists_topologicalVectorBundleOnPointsAtlas cn.1.over r cn.2.2.2.2.2.2.1).some ℂ
        exact (congrFun heq _).trans (masterNormalChernClass_spec _ _ _ ℂ).1
      rw [hc0, map_one]
    · exact hchern j
  have hembed : Function.Injective embedX := by
    have hd : Function.Injective decX := De.injective.comp LinearMap.inl_injective
    exact (Module.Flat.lTensor_preserves_injective_linearMap (M := ℂ) decX hd).comp ex.symm.injective
  have hτ (k : ℕ) : σX (τ k) = τ k := by
    have hf := (baseMirrorOriginFixed X I n r hr hrn codimension g frame one hOne P hP).1 k
    exact hembed ((hσX _).symm.trans ((Offline.mem_hodgeGroupComplexFixedSubspace_iff VB HB _).mp hf p))
  refine (hσX (base v)).trans (congrArg embedX ?_)
  refine baseSeries_equivariant_of_ringEquiv σX σ gysOrd hpush r ch hch τ hτ s
    (fun i : Σ d, Fin (r - 1) × ιZ d => i.2.1) bX' bZ' B ?_ v v' hx hz k m
  intro e' E' U' expQ' raw' i k
  have hraw : raw i = raw' i := by
    rcases i with i | i
    · exact congrArg (· * _) hE
    · exact (rawExceptionalSeries_smul push gysOrd hp (bZ' i) _ ((-1 : ℂ) ^ i.2.1.val) rfl
        (i.2.1.val + 1) prod).trans (rawExceptionalSeries_smul gysOrd gysOrd rfl (bZ' i) _
          ((-1 : ℂ) ^ i.2.1.val) rfl (i.2.1.val + 1) prod).symm
  refine (formula i k).trans ?_
  exact congrArg (fun q : PowerSeries (LaurentPolynomial HX) =>
    if 0 ≤ k ∧ s ∣ k then PowerSeries.coeff (k / s).toNat (expQ (-U) * q) else 0) hraw

end HodgeAtoms
