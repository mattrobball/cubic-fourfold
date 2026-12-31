module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
public import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input
public import HodgeAtoms.Nodes.«def».iritani.master_shifted_fourier_word
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.input_data.api
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.mem_cones
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.primary_zero
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.zero_exponent
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.base_fourier_columns.source_cone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.base_fourier_columns.source_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.base_fourier_columns.constant_slice

public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.initial_comparison_equivariant.base_component_equivariant.constant_raw
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.initial_comparison_equivariant.base_component_equivariant.ray_solution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.initial_comparison_equivariant.center_components_equivariant.projection_name
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.center_fourier_columns.constant_loop
import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate.api
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api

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

open HodgeAtoms.BlowupCoefficientRings
set_option linter.unusedSectionVars false

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))

attribute [local irreducible] masterFourierSourceFiltration CompletedFourierProjections

/-- Let `v` be a homogeneous equivariant class whose restriction to the component at infinity is an
ordinary class `φX` and whose restriction to the center is `φZ λ^t`. All coefficients of the base
projection of the lifted word on `v`, at zero bulk and zero curve: the inverse primary exponential
times the raw Gysin series of `φX`, `φZ` and `t`, read on multiples of the ramification index. -/
theorem baseFourierColumns_word_all
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (n r : ℕ) [SmoothOfRelativeDimension n X.over.hom]
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)]
    (hr : 2 ≤ r) (hrn : r ≤ n)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ampleW : AmpleRealDivisorClass C[X.over,I].blowUp)
    (h : DegenerationHyperplaneClasses g)
    {N : ℕ} (frame : MasterEquivariantFrame X I g N) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (Torus).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
      complexPoint_continuousSMul W[X.over,I]
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
    let F := ComplexPoint W[X.over,I]
    let H := BorelCohomologyRing F ℂ
    letI : Module (Polynomial ℂ) H :=
      Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let J := Fin N ×ₗ ℕ
    let weight (degree : Fin N → ℕ) (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let s := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let cn := masterCenterNormalData X I r hr codimension
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let iotaTop : TopCat.of (ComplexPoint cn.1.over) ⟶ TopCat.of (ComplexPoint X.over) :=
      TopCat.ofHom (Point.continuousMap (cn.2.1.hom ≫ Over.homMk I.subschemeι rfl))
    letI : SmoothOfRelativeDimension (n - r) cn.1.over.hom := by
      change SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)
      infer_instance
    letI := complexChartRealCharts n (ComplexPoint X.over)
    letI := complexChartRealCharts (n - r) (ComplexPoint cn.1.over)
    let oX := complexChartTauOrientationData n (ComplexPoint X.over)
    let oZ := complexChartTauOrientationData (n - r) (ComplexPoint cn.1.over)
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
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : ConnectedSpace X.over.left := inferInstance
    letI : Smooth X.over.hom := X.smooth
    let b := frame.basis
    let degree := frame.degree
    let chamber (l : Λ × ℤ) := l.1 ∈ lat.2.1.2.2 ∧ l.2 = 0
    let laurent (l : Λ × ℤ) := l.1 ∈ lat.2.1.1
    let chamberDegree (l : Λ × ℤ) := lat.1.2.2.2 l.1
    let laurentDegree (l : Λ × ℤ) := lat.1.2.2.2 l.1 + l.2 * (if Even (r : ℤ) then -2 else -1)
    let V := masterOrdinaryCoordinateSubgroup N₁[X.over] →
      (J →₀ ℕ) → LocalizedBorelLoopCohomology F ℂ
    let Filtration := Σ' (carrier : ℤ → Submodule ℂ V)
      (levels : ∀ w, ℕ → Submodule ℂ (carrier w)), ∀ w, Antitone (levels w)
    let ProjectionMaps (G : Filtration) := FourierProjectionMaps G
      (fourierTargetPositivePiece (ComplexPoint Xt.over) Λ J chamber chamberDegree (weight degree))
      (fourierTargetPositivePiece (ComplexPoint X.over) Λ J laurent laurentDegree (weight degree))
      (fourierTargetPositivePiece (ComplexPoint cn.1.over) Λ J laurent laurentDegree (weight degree)) r
    let G := masterFourierSourceFiltration X I r hr codimension g ampleW N b degree
    let tower (w : ℤ) : TauCeti.ModuleTower ℂ :=
      TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)
    let embed (w : ℤ) : (G.1 w) →ₗ[ℂ] (tower w).lim :=
      TauCeti.ModuleTower.toLimQuotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)
    ∀ (one : Fin N), frame.basis one = 1 →
      ∀ P : MasterFourierParameterSpace X I r hr codimension g
        (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)),
        GeometricFourierUnitFactorization X I r hr codimension g N
          frame.basis one frame.degree P →
      ∀ maps : ProjectionMaps G,
        CompletedFourierProjections X I r hr codimension g ampleW h N b degree P maps →
        ∀ word : ∀ d : ℕ, ↥(borelCohomology (ModuleCat.of ℂ ℂ) F d) → G.1 d,
          (∀ (d : ℕ) (v : ↥(borelCohomology (ModuleCat.of ℂ ℂ) F d)),
            ∃ R : (J →₀ ℕ) → localizedRationalGiventalSpace X.over I r hr codimension g ampleW,
              let p (δ : effectiveNumericalCurveClasses (W[X.over,I]).hom) (m : J →₀ ℕ) :=
                if δ = 0 ∧ m = 0 then
                  Finsupp.mapDomain (fun i => (i, (0 : ℕ))) (b.repr (DirectSum.of _ d v))
                else 0
              MasterFourierHomogeneousInput X I r hr codimension g ampleW N b degree d p R ∧
              (word d v).val = masterShiftedFourierWord X I r hr codimension g ampleW 0 0 R) →
          let τ (k : ℤ) := P.source.primary ((-k) • qExponent _) 0
          let U : PowerSeries (LaurentPolynomial HX) := PowerSeries.mk fun k : ℕ =>
            LaurentPolynomial.C (τ k) * LaurentPolynomial.T (-1)
          let expQ (u : PowerSeries (LaurentPolynomial HX)) : PowerSeries (LaurentPolynomial HX) :=
            PowerSeries.mk fun k : ℕ => ∑ i ∈ Finset.range (k + 1),
              (i.factorial : ℂ)⁻¹ • PowerSeries.coeff k (u ^ i)
          ∀ (d : ℕ) (v : ↥(borelCohomology (ModuleCat.of ℂ ℂ) F d)) (φX : HX)
            (φZ : OrdinaryCohomologyRing (ComplexPoint Z[X.over,I]) ℂ) (t : ℕ),
            (masterBorelRestriction (R := ℂ) X.over I g (DirectSum.of
              (fun n => (borelCohomology (ModuleCat.of ℂ ℂ) F n : Type)) d v)).1 =
              ordinaryToBorelCohomology (ComplexPoint X.over) (fun _ _ => rfl) φX →
            (masterBorelRestriction (R := ℂ) X.over I g (DirectSum.of
              (fun n => (borelCohomology (ModuleCat.of ℂ ℂ) F n : Type)) d v)).2.1 =
              ordinaryToBorelCohomology (ComplexPoint Z[X.over,I]) (fun _ _ => rfl) φZ *
                borelLambda (ComplexPoint Z[X.over,I]) ℂ ^ t →
            ∀ (s' : ℤ) (Ser : PowerSeries (LaurentPolynomial HX)), s' = (s : ℤ) →
              Ser = expQ (-U) * raw φX φZ t →
            ∀ k : ℤ,
              Polynomial.toLaurent ((maps.base d (embed d (word d v))).val (0, k) 0) =
                if 0 ≤ k ∧ s' ∣ k then PowerSeries.coeff (k / s').toNat Ser else 0 := by
  dsimp only
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (Torus).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
    complexPoint_continuousSMul W[X.over,I]
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
  intro one hone P hP maps hmaps word hword d v φX φZ t hφX hφZ s' Ser hs' hSer k
  obtain ⟨R, hR, hw⟩ := hword d v
  obtain ⟨-, -, bx, bt, cz, vx, _vt, _uz, hImg, -, hvx, -, hX, -, -, hRe⟩ :=
    completedFourierProjections_input_data X I r hr codimension g ampleW h N
      frame.basis frame.degree P maps hmaps d _ R hR
  obtain ⟨hv0, -, hReX, -⟩ := hRe 0 0
  have hspos := ramificationIndex_pos (r : ℤ) (by exact_mod_cast hr)
  have hslice := masterFourierHomogeneousInput_constant_slice X I r hr codimension g ampleW frame
    d _ R hR
  have hraw := masterFourierImages_constant_raw X I n r hr hrn codimension g ampleW frame d _ R hR
    _ (fun δ bulkIdx => by
      rw [intoAmbientLocalizedGiventalSpace_coeff]
      have hval := masterEffectiveOrdinaryCoordinate_val X I r hr codimension g δ
      rw [hval, dite_eq_left ⟨masterBlowupCurveEquiv X.over I δ.val,
        masterBlowupCurveEquiv_mem_effective X.over I δ.property, rfl⟩])
    bx bt cz hImg φX φZ t
    ((congrArg (fun y => (masterBorelRestrictionHom X.over I g y).1) hslice).trans
      (masterBorelRestrictionHom_constant_infinity X I g _ φX hφX))
    ((congrArg (fun y => (masterBorelRestrictionHom X.over I g y).2.1) hslice).trans
      (masterBorelRestrictionHom_constant_center X I g _ φZ t hφZ))
  have hray := baseSolution_ray_recover X I n r hr hrn codimension g frame one P hP vx bx hX
    (fun l m hl => (hvx l m hl).1) _ hraw
  clear hraw hslice hX hImg
  -- transport the evaluated coefficient to the weight of the word
  obtain ⟨q, hqp, hRe0⟩ := hReX.exists_name
  have hread : q (0, k) 0 = (maps.base d (TauCeti.ModuleTower.toLimQuotients (R := ℂ) _ _
      (word d v))).val (0, k) 0 := by
    let G := masterFourierSourceFiltration X I r hr codimension g ampleW N frame.basis frame.degree
    let read (w : ℤ) (x : G.1 w) := (maps.base w (TauCeti.ModuleTower.toLimQuotients (R := ℂ)
      (M := G.1 w) (G.2.1 w) (G.2.2 w) x)).val (0, k) 0
    have read_congr {w w' : ℤ} (hw : w = w') (x : G.1 w) (y : G.1 w') (hxy : x.val = y.val) :
        read w x = read w' y := by
      subst w'
      exact congrArg (read w) (Subtype.ext hxy)
    have hxe : masterShiftedFourierWord X I r hr codimension g ampleW
        ((0 : ℕ) • (⟨(0, ![0, 1, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]))
        (((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) R = (word d v).val := by
      rw [show (0 : ℕ) • (⟨(0, ![0, 1, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) = 0
        from zero_nsmul _, show ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) = 0 by simp]
      exact hw.symm
    have h5 := congrFun (congrFun hqp (0, k)) 0
    with_reducible exact h5.trans (read_congr (by simp) ⟨_, hv0⟩ (word d v) hxe)
  refine (congrArg Polynomial.toLaurent hread.symm).trans ?_
  subst hs' hSer
  clear hread hqp hReX
  have hδ : ∀ l : N₁[X.over] × (Fin 3 → ℤ),
      l + ((0 : ℕ) • ((0, ![0, 0, 1]) : N₁[X.over] × (Fin 3 → ℤ)) +
        (0 : ℕ) • ((0, ![0, 1, -1]) : N₁[X.over] × (Fin 3 → ℤ))) = l := by
    intro l
    rw [zero_nsmul, zero_nsmul, add_zero, add_zero]
  have hs0 : ((ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℕ) : ℤ) ≠ 0 := by
    exact_mod_cast hspos.ne'
  obtain ⟨hf1, hf2⟩ := blowupSubstitution_fibre_ray N₁[X.over]
    (ramificationIndex (r : ℤ) (by exact_mod_cast hr)) hs0
  by_cases hk : 0 ≤ k ∧ ((ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℕ) : ℤ) ∣ k
  · rw [ite_eq_left hk]
    obtain ⟨h0, m, rfl⟩ := hk
    have hm : 0 ≤ m := by
      by_contra hc
      have hsp : (0 : ℤ) < (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℕ) := by
        exact_mod_cast hspos
      nlinarith
    have hval := fourierCoefficientReindex_apply_of_injective hRe0
      (fun l₁ l₂ he => by
        dsimp only at he
        rw [hδ, hδ] at he
        exact blowupSubstitution_pair_injective _ hs0 he) ((-m) • qExponent _) 0
    dsimp only at hval
    rw [hδ, hf1 m] at hval
    refine (congrArg Polynomial.toLaurent hval).trans ((hray m).trans ?_)
    rw [ite_eq_left hm, Int.mul_ediv_cancel_left _ hs0]
  · rw [ite_eq_right hk]
    have hz : q (0, k) 0 = 0 := by
      refine fourierCoefficientReindex_eq_zero hRe0 (0, k) 0 fun l hl => ?_
      dsimp only at hl
      rw [hδ] at hl
      obtain ⟨m, hkm, rfl⟩ := hf2 l k hl
      have hm : ¬ 0 ≤ m := fun hm => hk ⟨by rw [hkm]; positivity, m, hkm⟩
      refine Polynomial.toLaurent_injective ?_
      exact (hray m).trans ((ite_eq_right hm).trans (map_zero _).symm)
    rw [hz, map_zero]

end HodgeAtoms
