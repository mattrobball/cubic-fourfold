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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.center_fourier_columns.center_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.center_fourier_columns.center_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.base_fourier_columns.infinity_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.initial_comparison_equivariant.base_component_equivariant.raw_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.initial_comparison_equivariant.base_component_equivariant.push_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.initial_comparison_equivariant.base_component_equivariant.columns_projection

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

set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

/-- The unnormalized Euler series, written with the linear Gysin map. -/
theorem iritaniBaseEulerSeries_eq_gysinTotal
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (n r : ℕ) [SmoothOfRelativeDimension n X.over.hom]
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)]
    (hr : 2 ≤ r) (hrn : r ≤ n)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) :
    let cn := masterCenterNormalData X I r hr codimension
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let YZ := Over.mk (I.subschemeι ≫ X.over.hom)
    let HC := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
    let iotaTop : TopCat.of (ComplexPoint cn.1.over) ⟶ TopCat.of (ComplexPoint X.over) :=
      TopCat.ofHom (Point.continuousMap (cn.2.1.hom ≫ Over.homMk I.subschemeι rfl))
    letI : SmoothOfRelativeDimension (n - r) cn.1.over.hom := by
      change SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)
      infer_instance
    letI := complexChartRealCharts n (ComplexPoint X.over)
    letI := complexChartRealCharts (n - r) (ComplexPoint cn.1.over)
    let oX' := complexChartTauOrientationData n (ComplexPoint X.over)
    let oZ' := complexChartTauOrientationData (n - r) (ComplexPoint cn.1.over)
    let gysOrd : HC →ₗ[ℂ] HX :=
      DirectSum.toModule ℂ ℕ _ fun k =>
        (DirectSum.lof ℂ ℕ _ (k + 2 * r)).comp
          (bettiOrientedGysinPushforward ℂ (2 * (n - r)) (2 * n)
            (ComplexPoint cn.1.over) (ComplexPoint X.over) oZ' oX' iotaTop k (k + 2 * r) (by omega))
    let c := algebraicBundleChernClass cn.1.over r cn.2.2.2.2.2.2.1 ℂ
    let e (ν : ℕ) : Polynomial HC :=
      ∑ i : Fin (r + 1),
        Polynomial.C (c (i.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))) *
          ((-(ν : ℂ)) • (Polynomial.X : Polynomial HC)) ^ (r - i.val)
    let prod (k : ℕ) := ((List.range (k - 1)).map fun t => e (t + 1)).prod
    iritaniBaseEulerSeries X I n r hr hrn codimension = PowerSeries.mk fun k : ℕ =>
      if k = 0 then 1 else ∑ m ∈ (prod k).support,
        LaurentPolynomial.C ((k.factorial : ℂ)⁻¹ • gysOrd ((prod k).coeff m)) *
          LaurentPolynomial.T ((m : ℤ) - k) := by
  intro cn HX YZ HC iotaTop oX' oZ' gysOrd c e prod
  have hp := basePush_eq_gysinTotal X I n r hr hrn codimension
  refine (iritaniBaseEulerSeries_def X I n r hr hrn codimension).trans ?_
  refine PowerSeries.ext fun k => ?_
  refine (PowerSeries.coeff_mk _ _).trans (Eq.trans ?_ (PowerSeries.coeff_mk _ _).symm)
  by_cases hk : k = 0
  · exact (ite_eq_left hk).trans (ite_eq_left hk).symm
  refine (ite_eq_right hk).trans (Eq.trans ?_ (ite_eq_right hk).symm)
  exact Finset.sum_congr rfl fun m _ => congrArg (fun b : HX =>
    LaurentPolynomial.C ((k.factorial : ℂ)⁻¹ • b) * LaurentPolynomial.T ((m : ℤ) - k))
      (congrFun hp ((prod k).coeff m))

/-- The exact base columns: on multiples of the ramification index, the inverse primary exponential
times the raw column, which is the Euler series times an ambient class, or the Gysin series of an
exceptional class. -/
theorem initialBaseColumns_formula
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
    (one : Fin N) (hOne : frame.basis one = 1)
    (P : MasterFourierParameterSpace X I r hr codimension g
      (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)))
    (hP : GeometricFourierUnitFactorization X I r hr codimension g N frame.basis one
      frame.degree P)
    (B) (C)
    (hBC : IritaniInitialSliceColumns X I r hr codimension g ampleW h bX bZ
      (unitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))
      (unitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _)) frame P B C) :
    let cn := masterCenterNormalData X I r hr codimension
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let YZ := Over.mk (I.subschemeι ≫ X.over.hom)
    let HC := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
    let K := (Σ d, ιX d) ⊕ (Σ d, Fin (r - 1) × ιZ d)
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
    ∀ i k, Polynomial.toLaurent (B i k) =
      if 0 ≤ k ∧ s ∣ k then PowerSeries.coeff (k / s).toNat (expQ (-U) * raw i) else 0 := by
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj ((Torus).X) W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) := trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
  intro cn HX YZ HC K
  letI : IsProjective X.over.hom := X.projective
  letI : IsProjective YZ.hom := closedSubscheme_isProjective ℂ X.over.hom I.subschemeι
  letI : SmoothOfRelativeDimension (n - r) YZ.hom := inferInstanceAs (SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom))
  letI : T2Space (ComplexPoint X.over) := IsProjective.complexPoint_t2Space
  letI : T2Space (ComplexPoint YZ) := IsProjective.complexPoint_t2Space
  letI : CompactSpace (ComplexPoint X.over) := IsProjective.complexPoint_compactSpace
  letI : CompactSpace (ComplexPoint YZ) := IsProjective.complexPoint_compactSpace
  letI := complexChartRealCharts n (ComplexPoint X.over)
  letI := complexChartRealCharts (n - r) (ComplexPoint YZ)
  letI : SmoothOfRelativeDimension (n - r) cn.1.over.hom := by
    change SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)
    infer_instance
  letI := complexChartRealCharts (n - r) (ComplexPoint cn.1.over)
  letI : T2Space (ComplexPoint cn.1.over) := inferInstanceAs (T2Space (ComplexPoint YZ))
  letI : CompactSpace (ComplexPoint cn.1.over) := inferInstanceAs (CompactSpace (ComplexPoint YZ))
  letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  letI : ConnectedSpace X.over.left := inferInstance
  letI : ConnectedSpace I.subscheme := inferInstance
  letI : Smooth X.over.hom := X.smooth
  intro FC Nb c e oX oZ inclusion push τ E U expQ stride s raw i k
  let iotaTop : TopCat.of (ComplexPoint cn.1.over) ⟶ TopCat.of (ComplexPoint X.over) :=
    TopCat.ofHom (Point.continuousMap (cn.2.1.hom ≫ Over.homMk I.subschemeι rfl))
  let oX' := complexChartTauOrientationData n (ComplexPoint X.over)
  let oZ' := complexChartTauOrientationData (n - r) (ComplexPoint cn.1.over)
  let gysOrd : HC →ₗ[ℂ] HX :=
    DirectSum.toModule ℂ ℕ _ fun k =>
      (DirectSum.lof ℂ ℕ _ (k + 2 * r)).comp
        (bettiOrientedGysinPushforward ℂ (2 * (n - r)) (2 * n)
          (ComplexPoint cn.1.over) (ComplexPoint X.over) oZ' oX' iotaTop k (k + 2 * r) (by omega))
  let prod (k : ℕ) := ((List.range (k - 1)).map fun t => e (t + 1)).prod
  have hp : push = gysOrd := basePush_eq_gysinTotal X I n r hr hrn codimension
  have hE : E = _ := iritaniBaseEulerSeries_eq_gysinTotal X I n r hr hrn codimension
  obtain ⟨Φ, hB, key⟩ := initialBaseColumns_projection X I n r hr hrn codimension g h ampleW bX bZ
    unitX unitZ frame one hOne P hP B C hBC
  have hzero : ∀ d : ℕ, Φ k d 0 = 0 := by
    intro d
    apply Polynomial.toLaurent_injective
    refine (key d 0 0 0 0 (by rw [map_zero, map_zero, map_zero]; rfl)
      (by rw [map_zero, map_zero, map_zero, zero_mul]; rfl) 0 ?_ k).trans ?_
    · refine Eq.symm ((congrArg _ ?_).trans (mul_zero _))
      exact rawSeries_zero gysOrd _ (map_zero _) 0 prod
    · rw [map_zero, map_zero, ite_self]
  rw [hB]
  rcases i with i | ⟨q, l, m⟩
  · refine (congrArg Polynomial.toLaurent (DFinsupp.sum_single_index
      (h := fun (d : ℕ) w => Φ k d w) (hzero i.1))).trans ?_
    have hresX := actualSliceFamily_fst_infinityRestriction X.over ⟨X.isIntegral, X.projective⟩ I r
      hr codimension g h bX bZ (unitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))
      (unitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _)) i.1 i.2
    have hresZ := actualSliceFamily_fst_centerRestriction X.over ⟨X.isIntegral, X.projective⟩ I r hr
      codimension g h bX bZ (unitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))
      (unitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _)) i.1 i.2
    refine key i.1 _ _ _ 0 hresX (hresZ.trans (by rw [pow_zero, mul_one])) _ ?_ k
    refine congrArg (expQ (-U) * ·) ?_
    refine (congrArg (· * _) hE).trans ?_
    refine rawEulerSeries_mul_C gysOrd _ _ (fun v => ?_) prod
    refine Eq.trans (congrArg (fun b => gysOrd (v * b)) ?_)
      (gysinTotal_mul_pullback oZ' oX' iotaTop (2 * r) (by omega) v (DirectSum.of _ i.1 (bX i.1 i.2)))
    have hq := Stack.ordinaryCohomologyPullback_lof ℂ (TopCat.ofHom (Point.continuousMap
        inclusion)) i.1 (bX i.1 i.2)
    refine (masterCenterNormalData_pullback_apply X I r hr codimension _).trans (hq.symm.trans ?_)
    refine congrArg (fun j : TopCat.of (ComplexPoint cn.1.over) ⟶ TopCat.of (ComplexPoint X.over) =>
      ordinaryCohomologyPullback ℂ j.hom (DirectSum.of _ i.1 (bX i.1 i.2))) ?_
    change _ = TopCat.ofHom (Point.continuousMap (𝟙 YZ ≫ inclusion))
    rw [Category.id_comp]
  · refine (congrArg Polynomial.toLaurent (DFinsupp.sum_single_index
      (h := fun (d : ℕ) w => Φ k d w) (hzero (2 * l.val + q + 2)))).trans ?_
    have hresX := actualSliceFamily_snd_infinityRestriction X.over ⟨X.isIntegral, X.projective⟩ I r
      hr codimension g h bX bZ (unitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))
      (unitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _)) q l m
    have hresZ := actualSliceFamily_snd_centerRestriction X.over ⟨X.isIntegral, X.projective⟩ I r hr
      codimension g h bX bZ (unitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))
      (unitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _)) q l m
    refine key (2 * l.val + q + 2) _ 0 _ (l.val + 1) (hresX.trans (map_zero _).symm) hresZ _ ?_ k
    refine congrArg (expQ (-U) * ·) ?_
    exact rawExceptionalSeries_smul push gysOrd hp _ _ ((-1 : ℂ) ^ l.val) (map_smul _ _ _)
      (l.val + 1) prod

end HodgeAtoms
