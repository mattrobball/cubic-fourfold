module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input
public import HodgeAtoms.Nodes.«def».iritani.master_shifted_fourier_word
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.center_fourier_columns.center_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.center_fourier_columns.center_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.«def».iritani.initial_slice_columns
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
import HodgeAtoms.Nodes.«def».iritani.initial_slice_columns.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.api

public import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class
public import HodgeAtoms.Nodes.«def».iritani.borel_loop_map
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_polynomial
public import HodgeAtoms.Nodes.«def».iritani.givental_shift_public.iritaniChernMultiplier
public import HodgeAtoms.Nodes.«def».iritani.iritani_base_euler_series
public import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactors_central_and_isUnit
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterNormalChernClasses_exists_unique
public import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion
public import HodgeAtoms.Nodes.«def».iritani.regular_fixed_divisor_kirwan_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.initial_comparison_equivariant.base_component_equivariant.word_all
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring (AmpleRealDivisorClass)
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj DirectSum BigOperators Classical AlgebraicGeometry ContDiff Manifold TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index

set_option linter.unusedSectionVars false

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))

attribute [local irreducible] masterFourierSourceFiltration CompletedFourierProjections

/-- The base columns, read through one projection `Φ`: `B i k` is the value of `Φ` on the slice
class of index `i`, and on every class whose restrictions to the component at infinity and to the
center are `φX` and `φZ λ^t` the projection is the inverse primary exponential times the raw Gysin
series of `φX`, `φZ` and `t`, read on multiples of the ramification index. -/
theorem initialBaseColumns_projection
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
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : ConnectedSpace X.over.left := inferInstance
    letI : Smooth X.over.hom := X.smooth
    let cn := masterCenterNormalData X I r hr codimension
    let iotaTop : TopCat.of (ComplexPoint cn.1.over) ⟶ TopCat.of (ComplexPoint X.over) :=
      TopCat.ofHom (Point.continuousMap (cn.2.1.hom ≫ Over.homMk I.subschemeι rfl))
    letI : SmoothOfRelativeDimension (n - r) cn.1.over.hom := by
      change SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)
      infer_instance
    letI := complexChartRealCharts n (ComplexPoint X.over)
    letI := complexChartRealCharts (n - r) (ComplexPoint cn.1.over)
    let oX := complexChartTauOrientationData n (ComplexPoint X.over)
    let oZ := complexChartTauOrientationData (n - r) (ComplexPoint cn.1.over)
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let HC := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
    let gysOrd : HC →ₗ[ℂ] HX :=
      DirectSum.toModule ℂ ℕ _ fun k =>
        (DirectSum.lof ℂ ℕ _ (k + 2 * r)).comp
          (bettiOrientedGysinPushforward ℂ (2 * (n - r)) (2 * n)
            (ComplexPoint cn.1.over) (ComplexPoint X.over) oZ oX iotaTop k (k + 2 * r) (by omega))
    let c := algebraicBundleChernClass cn.1.over r cn.2.2.2.2.2.2.1 ℂ
    let ord (ν : ℕ) : Polynomial HC :=
      ∑ i : Fin (r + 1),
        Polynomial.C (c (i.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))) *
          ((-(ν : ℂ)) • (Polynomial.X : Polynomial HC)) ^ (r - i.val)
    let raw (φX : HX) (φZ : OrdinaryCohomologyRing (ComplexPoint Z[X.over,I]) ℂ) (t : ℕ) :
        PowerSeries (LaurentPolynomial HX) := PowerSeries.mk fun k : ℕ =>
      if k = 0 then LaurentPolynomial.C φX else
        let beta : HC := ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom) φZ
        let product := ((List.range (k - 1)).map fun j => ord (j + 1)).prod *
          (Polynomial.C beta * ((k : ℂ) • (Polynomial.X : Polynomial HC)) ^ t)
        ∑ m ∈ product.support,
          LaurentPolynomial.C ((k.factorial : ℂ)⁻¹ • gysOrd (product.coeff m)) *
            LaurentPolynomial.T ((m : ℤ) - k)
    let τ (k : ℤ) := P.source.primary ((-k) • qExponent _) 0
    let U : PowerSeries (LaurentPolynomial HX) := PowerSeries.mk fun k : ℕ =>
      LaurentPolynomial.C (τ k) * LaurentPolynomial.T (-1)
    let expQ (u : PowerSeries (LaurentPolynomial HX)) : PowerSeries (LaurentPolynomial HX) :=
      PowerSeries.mk fun k : ℕ => ∑ i ∈ Finset.range (k + 1),
        (i.factorial : ℂ)⁻¹ • PowerSeries.coeff k (u ^ i)
    let F := ComplexPoint W[X.over,I]
    let stride : ℤ := if Even r then 1 else 2
    let s := stride * ((r : ℤ) - 1)
    let a := actualSliceFamily X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension g h bX bZ
      (unitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))
      (unitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))
    let cX (i : Σ d, ιX d) : BorelCohomologyRing F ℂ := DirectSum.of _ i.1 (a.1 i.1 i.2)
    let cZ (i : Σ d, Fin (r - 1) × ιZ d) : BorelCohomologyRing F ℂ :=
      DirectSum.of _ (2 * i.2.1.val + i.1 + 2) (a.2.1 i.1 i.2.1 i.2.2)
    ∃ Φ : ℤ → ∀ d : ℕ, ↥(borelCohomology (ModuleCat.of ℂ ℂ) F d) → Polynomial HX,
      (∀ i k, B i k = ∑ d ∈ (Sum.elim cX cZ i).support, Φ k d ((Sum.elim cX cZ i) d)) ∧
      ∀ (d : ℕ) (v : ↥(borelCohomology (ModuleCat.of ℂ ℂ) F d)) (φX : HX)
        (φZ : OrdinaryCohomologyRing (ComplexPoint Z[X.over,I]) ℂ) (t : ℕ),
        (masterBorelRestriction (R := ℂ) X.over I g (DirectSum.of
          (fun n => (borelCohomology (ModuleCat.of ℂ ℂ) F n : Type)) d v)).1 =
          ordinaryToBorelCohomology (ComplexPoint X.over) (fun _ _ => rfl) φX →
        (masterBorelRestriction (R := ℂ) X.over I g (DirectSum.of
          (fun n => (borelCohomology (ModuleCat.of ℂ ℂ) F n : Type)) d v)).2.1 =
          ordinaryToBorelCohomology (ComplexPoint Z[X.over,I]) (fun _ _ => rfl) φZ *
            borelLambda (ComplexPoint Z[X.over,I]) ℂ ^ t →
        ∀ Ser : PowerSeries (LaurentPolynomial HX), Ser = expQ (-U) * raw φX φZ t →
        ∀ k : ℤ, Polynomial.toLaurent (Φ k d v) =
          if 0 ≤ k ∧ s ∣ k then PowerSeries.coeff (k / s).toNat Ser else 0 := by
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
  letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  letI : ConnectedSpace X.over.left := inferInstance
  letI : Smooth X.over.hom := X.smooth
  intro cn iotaTop
  letI : SmoothOfRelativeDimension (n - r) cn.1.over.hom := by
    change SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)
    infer_instance
  letI := complexChartRealCharts n (ComplexPoint X.over)
  letI := complexChartRealCharts (n - r) (ComplexPoint cn.1.over)
  intro oX oZ HX HC gysOrd c ord raw τ U expQ F stride s a cX cZ
  have hs : ((ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℕ) : ℤ) = s := by
    unfold s stride
    rw [ramificationIndex_natCast]
    simp only [Int.even_natCast]
    split
    · rw [one_mul]
    · rfl
  obtain ⟨maps, word, hmaps, hword, hB, -⟩ :=
    (iritaniInitialSliceColumns_iff X I r hr codimension g ampleW h bX bZ _ _
      frame P B C).mp hBC
  refine ⟨fun k d w => (maps.base (d : ℤ) (TauCeti.ModuleTower.toLimQuotients (R := ℂ)
    _ _ (word d w))).val (0, k) 0, hB, fun d v φX φZ t hX hZ Ser hSer k => ?_⟩
  exact baseFourierColumns_word_all X I n r hr hrn codimension g ampleW h frame one hOne P hP
    maps hmaps word hword d v φX φZ t hX hZ s Ser hs.symm hSer k

end HodgeAtoms
