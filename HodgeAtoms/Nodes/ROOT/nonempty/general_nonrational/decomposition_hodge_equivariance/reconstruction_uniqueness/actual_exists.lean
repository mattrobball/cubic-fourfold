module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series.api
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation
public import HodgeAtoms.Nodes.«def».iritani.coordinate_inverse
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_connection_data
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.degrees
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.center_zero
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.origin
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.point_continuous_map_comp
public import HodgeAtoms.Nodes.«def».iritani.descendant_matrix_evaluation.exists
public import HodgeAtoms.Nodes.«def».iritani.descendant_matrix_evaluation.origin
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.actual_translated
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.actual_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.point_order
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite
public import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
import TauCeti.LinearAlgebra.Finsupp.VectorSpace
public noncomputable section

open TauCeti.AlgebraicGeometry.Chow (cyclesOfDimension cycleClass mem_cyclesOfDimension_iff mem_pointsOfDimension)
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj DirectSum BigOperators Classical AlgebraicGeometry ContDiff Manifold TensorProduct
open TauCeti
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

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

local notation "Idx(" a "," b "," r ")" => (Σ q, a q) ⊕ (Σ q, Fin (r - 1) × b q)
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- Reconstruction input series exist for every blowup: translated coordinates, comparison matrix
and normalized descendant matrix. -/
theorem iritaniReconstructionInputSeries_exists
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ampleX : AmpleRealDivisorClass X.scheme)
    (ampleW : AmpleRealDivisorClass C[X.over,I].blowUp)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i = unitClass (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i = unitClass (TopCat.of (ComplexPoint Z[X.over,I])))
    {N : ℕ} (frame : MasterEquivariantFrame X I g N)
    (P : MasterFourierParameterSpace X I r hr codimension g
      (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)))
    (one : Fin N) (hOne : frame.basis one = 1)
    (hP : GeometricFourierUnitFactorization X I r hr codimension g N frame.basis one frame.degree P)
    [Fintype (Idx(ιX,ιZ,r))] [LinearOrder (Idx(ιX,ιZ,r))]
    [Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)]
    (bXt : Module.Basis (Idx(ιX,ιZ,r)) ℂ (OrdinaryCohomologyRing
      (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ)) :
    let K := Idx(ιX,ιZ,r)
    let ux := hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let uz := hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let actual := IritaniReconstructionInputSeries X I r hr codimension g ampleX ampleW h bX bZ hUnitX hUnitZ frame P one hOne hP bXt
    (∀ i, bXt i = finiteSliceKirwanClasses X I r hr codimension g h bX bZ ux uz i) →
    ∃ coords Ψ M, actual coords Ψ M := by
  intro K ux uz actual hbasis
  obtain ⟨curve, coords, hcurve, hfam⟩ := iritaniActualTranslatedCoordinates X I r hr codimension g
    ampleX ampleW h bX bZ hUnitX hUnitZ frame P one hOne hP bXt hbasis
  obtain ⟨Ψ, A, B, C, Aθ, Φθ, ΨW, Tθ, Vθ, hcomp, hTθ, hVinv, hAθ, hΦX, hΦZ, hAunit, hloop,
    hΨ⟩ := iritaniActualComparison X I r hr codimension g ampleX ampleW h
      bX bZ hUnitX hUnitZ frame P one hOne hP bXt hbasis curve
  -- local copies of the telescope definitions, defeq to the goal's
  let cn := masterCenterNormalData X I r hr codimension
  let ex := masterFourierNovikovExponents X I r hr codimension g
  let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
  let stride : ℕ := if Even r then 1 else 2
  let p : Idx(ιX, ιZ, r) → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
  let deg : Idx(ιX, ιZ, r) → ℤ := Sum.elim (fun i => i.1) (fun i => i.1)
  let uxL := hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
  let uzL := hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
  let maps := finiteSliceNormalizedSeries X I r hr codimension g h bX bZ uxL uzL N
    frame.basis one frame.degree hOne frame.homogeneous P hP bXt ampleW
  let target := Sum.elim maps.2.1 (fun i : Σ d, Fin (r - 1) × ιZ d =>
    maps.2.2 i.2.1 ⟨i.1, i.2.2⟩)
  let DX := effectiveNumericalCurveClasses X.structureMap
  let e := (ampleCurveEnergy X.structureMap ampleX).comp DX.subtype
  let eW := masterEffectiveEnergy X.over I r hr codimension g
    (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ampleW
  let gen (i : Idx(ιX, ιZ, r)) : 𝒮(p, e, LaurentSeries ℂ) :=
    TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.X p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) i)
  let emb (v : LaurentSeries ℂ) : 𝒮(p, e, LaurentSeries ℂ) :=
    TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) v)
  let c := fun i : Idx(ιX, ιZ, r) => ((coords i).coeff 0).coeff 0
  obtain ⟨V, targetAtU, hVinvV, hsub, hco, -⟩ :=
    (isTranslatedSliceCoordinateFamily_iff p e eW curve stride maps.1 target coords
      (fun i => coords i - emb (c i))).mp hfam
  have hVinvF := (isAdmissibleCoordinateInverse_iff p eW maps.1 V).mp hVinvV
  have hs : 0 < stride := by unfold stride; split <;> decide
  have hen := masterEffectiveEnergy_pos_and_finite X.over I r hr codimension _ g ampleW
  -- the center isomorphism identifies the cohomology rings of the center variety and of the
  -- closed fiber; the pullback along it is therefore bijective
  have hbij : Function.Bijective
      (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)) := by
    refine ⟨fun x y hxy => ?_, fun y =>
      ⟨ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv) y, ?_⟩⟩
    · have e1 : ∀ z, ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
          (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom) z) = z := by
        intro z
        rw [← ordinaryCohomologyPullback_comp, ← Point_continuousMap_comp, CategoryTheory.Iso.inv_hom_id cn.2.1]
        have hid : Point.continuousMap (𝟙 (Over.mk (I.subschemeι ≫ X.over.hom))) =
            ContinuousMap.id _ := by
          ext w
          exact congrArg Over.Hom.left (Category.comp_id w)
        rw [hid]
        exact ordinaryCohomologyPullback_id _ z
      have h2 := congrArg (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)) hxy
      rwa [e1, e1] at h2
    · rw [← ordinaryCohomologyPullback_comp, ← Point_continuousMap_comp, CategoryTheory.Iso.hom_inv_id cn.2.1]
      have hid : Point.continuousMap (𝟙 cn.1.over) =
          ContinuousMap.id _ := by
        ext w
        exact congrArg Over.Hom.left (Category.comp_id w)
      rw [hid]
      exact ordinaryCohomologyPullback_id _ y
  let base : Module.Basis (Σ d, ιX d) ℂ (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ) :=
    DFinsupp.basis bX
  let φ := AlgEquiv.ofBijective (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)) hbij
  let center : Module.Basis (Σ d, ιZ d) ℂ (OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ) :=
    (DFinsupp.basis bZ).map φ.toLinearEquiv
  have hbase : ∀ i : Σ d, ιX d,
      base i = (DirectSum.of _ i.1 (bX i.1 i.2) : OrdinaryCohomologyRing (ComplexPoint X.over) ℂ) := by
    intro i
    show DFinsupp.basis bX i = (DirectSum.of _ i.1 (bX i.1 i.2) : OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
    rw [DFinsupp.basis_apply]
    rfl
  have hcenter : ∀ i : Σ d, ιZ d, center i = ordinaryCohomologyPullback ℂ
      (Point.continuousMap cn.2.1.hom) (DirectSum.of _ i.1 (bZ i.1 i.2)) := by
    intro i
    show (DFinsupp.basis bZ).map φ.toLinearEquiv i = _
    rw [Module.Basis.map_apply, DFinsupp.basis_apply]
    rfl
  let t := fun i : Σ d, ιX d => gen (.inl i) + emb (c (.inl i))
  let s : Fin (r - 1) → (Σ d, ιZ d) →
      TauCeti.NovikovSeries
        (TauCeti.SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)))
        DX e := fun j i =>
    let q := c (.inr ⟨i.1, j, i.2⟩)
    let shift := (((r - 1 : ℕ) : ℂ) * lambdaPhase r j.val) * (center.repr 1 i)
    let hj := ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
      (masterCenterBranchShift X I r hr codimension j)
    gen (.inr ⟨i.1, j, i.2⟩) + emb (q + HahnSeries.single (-(stride : ℤ)) shift -
      HahnSeries.single 0 (center.repr hj i))
  have ht0 : ∀ i : Σ d, ιX d,
      (((t i).coeff (0 : DX)).coeff (0 : Idx(ιX, ιZ, r) →₀ ℕ)) = c (.inl i) := by
    intro i
    show ((gen (.inl i) + emb (c (.inl i))).coeff 0).coeff 0 = _
    rw [NovikovSeries.coeff_add, SuperMvPowerSeries.coeff_add,
      NovikovSeries.coeff_single_same, NovikovSeries.coeff_single_same,
      SuperMvPowerSeries.coeff_X_ne
        (fun h => (Finsupp.single_ne_zero).mpr (one_ne_zero : (1 : ℕ) ≠ 0) h.symm),
      SuperMvPowerSeries.coeff_zero_C, zero_add]
  have hs0 : ∀ (j : Fin (r - 1)) (i : Σ d, ιZ d),
      ((s j i).coeff (0 : DX)) =
        TauCeti.SuperMvPowerSeries.X p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))
            (.inr ⟨i.1, j, i.2⟩) +
          TauCeti.SuperMvPowerSeries.C p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))
            (c (.inr ⟨i.1, j, i.2⟩) +
              HahnSeries.single (-(stride : ℤ))
                ((((r - 1 : ℕ) : ℂ) * lambdaPhase r j.val) * (center.repr 1 i)) -
              HahnSeries.single 0 (center.repr
                (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
                  (masterCenterBranchShift X I r hr codimension j)) i)) := by
    intro j i
    show ((gen (.inr ⟨i.1, j, i.2⟩) + emb _).coeff 0) = _
    rw [NovikovSeries.coeff_add, NovikovSeries.coeff_single_same,
      NovikovSeries.coeff_single_same]
  have hsj0 : ∀ (j : Fin (r - 1)) (i : Σ d, ιZ d),
      (((s j i).coeff (0 : DX)).coeff (0 : Idx(ιX, ιZ, r) →₀ ℕ)) =
        c (.inr ⟨i.1, j, i.2⟩) +
          HahnSeries.single (-(stride : ℤ))
            ((((r - 1 : ℕ) : ℂ) * lambdaPhase r j.val) * (center.repr 1 i)) -
          HahnSeries.single 0 (center.repr
            (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
              (masterCenterBranchShift X I r hr codimension j)) i) := by
    intro j i
    rw [hs0 j i]
    rw [SuperMvPowerSeries.coeff_add,
      SuperMvPowerSeries.coeff_X_ne (fun h => (Finsupp.single_ne_zero).mpr one_ne_zero h.symm),
      SuperMvPowerSeries.coeff_zero_C, zero_add]
  obtain ⟨hpointX, hpointZ⟩ := translatedSlice_point_order X I r hr codimension g ampleX ampleW h
    bX bZ hUnitX hUnitZ frame P one hOne hP bXt hbasis curve coords hcurve hfam
  have hpZ : ∀ (j : Fin (r - 1)) (i : Σ d, ιZ d) (k : ℤ), k ≤ 0 →
      (c (.inr ⟨i.1, j, i.2⟩) +
        HahnSeries.single (-(stride : ℤ))
          ((((r - 1 : ℕ) : ℂ) * lambdaPhase r j.val) * (center.repr 1 i)) -
        HahnSeries.single 0 (center.repr
          (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
            (masterCenterBranchShift X I r hr codimension j)) i)).coeff k = 0 :=
    hpointZ center hcenter
  have hc0 : curve 0 = 0 := by
    apply Subtype.ext
    show (curve 0).val = (0 : lat.2.1.1).val
    rw [hcurve 0]
    rfl
  have hco0 : ∀ i k, ((c i).coeff k) = if (stride : ℤ) ∣ k then
      (((targetAtU i).coeff (0 : lat.2.1.1)).coeff (0 : Idx(ιX, ιZ, r) →₀ ℕ)).coeff
        (k / stride) else 0 := by
    intro i k
    have h := hco i (0 : DX) (0 : Idx(ιX, ιZ, r) →₀ ℕ) k
    rw [hc0] at h
    exact h
  have htarget : ∀ i, ((targetAtU i).coeff (0 : lat.2.1.1)).coeff
      (0 : Idx(ιX, ιZ, r) →₀ ℕ) = ((target i).coeff (0 : lat.2.1.1)).coeff
      (0 : Idx(ιX, ιZ, r) →₀ ℕ) := by
    intro i
    exact novikovSuperSubstitution_origin hen.1 (fun a => (hVinvF a).1) (hsub i)
  have hpar2 : ∀ (n : ℕ) (q : ℤ), (n : ℤ) = 2 + 2 * q → (n : ZMod 2) = 0 := by
    intro n q hq
    have two_zmod : (2 : ZMod 2) = 0 := by decide
    have e : ((n : ℤ) : ZMod 2) = ((2 + 2 * q : ℤ) : ZMod 2) :=
      congrArg (fun x : ℤ => (x : ZMod 2)) hq
    push_cast at e
    rw [two_zmod] at e
    simpa using e
  have hone_ne : ∀ x : ZMod 2, x ≠ 1 → x = 0 := by
    decide
  have htwo_zmod : (2 : ZMod 2) = 0 := by decide
  -- the homogeneous grading of the normalized series, specialized at the zero exponent
  obtain ⟨-, hK2, hK3⟩ := finiteSliceNormalizedSeries_homogeneous X I r hr codimension g h
    bX bZ uxL uzL N frame.basis one frame.degree hOne frame.homogeneous P hP bXt hbasis ampleW
  have cil : ∀ (i : Σ d, ιX d) (k : ℤ), ((c (.inl i)).coeff k) ≠ 0 →
      ∃ q : ℤ, k = (stride : ℤ) * q ∧ (i.1 : ℤ) = 2 + 2 * q := by
    intro i k hne
    have h2 := hco0 (.inl i) k
    rw [h2] at hne
    have hs0z : (stride : ℤ) ≠ 0 := by
      have h1 : (0 : ℤ) < (stride : ℤ) := by exact_mod_cast hs
      omega
    by_cases hdiv : (stride : ℤ) ∣ k
    · obtain ⟨q, hqk⟩ := hdiv
      rw [if_pos ⟨q, hqk⟩, htarget (.inl i)] at hne
      have hne' : (((maps.2.1 i).coeff (0 : lat.2.1.1)).coeff
          (0 : Idx(ιX, ιZ, r) →₀ ℕ)).coeff q ≠ 0 := by
        rw [hqk, Int.mul_ediv_cancel_left q hs0z] at hne
        exact hne
      refine ⟨q, hqk, ?_⟩
      by_contra hcon
      apply hne'
      apply hK2 i (0 : lat.2.1.1) (0 : Idx(ιX, ιZ, r) →₀ ℕ) q
      intro heq
      dsimp only at heq
      have hval : ((0 : lat.2.1.1).val) = 0 := rfl
      rw [hval, map_zero, Finsupp.sum_zero_index] at heq
      omega
    · rw [if_neg hdiv] at hne
      exact absurd rfl hne
  have csj : ∀ (j : Fin (r - 1)) (i : Σ d, ιZ d) (k : ℤ),
      ((c (.inr ⟨i.1, j, i.2⟩)).coeff k) ≠ 0 →
      ∃ q : ℤ, k = (stride : ℤ) * q ∧ (i.1 : ℤ) = 2 + 2 * q := by
    intro j i k hne
    have h2 := hco0 (.inr ⟨i.1, j, i.2⟩) k
    rw [h2] at hne
    have hs0z : (stride : ℤ) ≠ 0 := by
      have h1 : (0 : ℤ) < (stride : ℤ) := by exact_mod_cast hs
      omega
    by_cases hdiv : (stride : ℤ) ∣ k
    · obtain ⟨q, hqk⟩ := hdiv
      rw [if_pos ⟨q, hqk⟩, htarget (.inr ⟨i.1, j, i.2⟩)] at hne
      have hne' : (((maps.2.2 j i).coeff (0 : lat.2.1.1)).coeff
          (0 : Idx(ιX, ιZ, r) →₀ ℕ)).coeff q ≠ 0 := by
        rw [hqk, Int.mul_ediv_cancel_left q hs0z] at hne
        exact hne
      refine ⟨q, hqk, ?_⟩
      by_contra hcon
      apply hne'
      apply hK3 j i (0 : lat.2.1.1) (0 : Idx(ιX, ιZ, r) →₀ ℕ) q
      intro heq
      dsimp only at heq
      have hval : ((0 : lat.2.1.1).val) = 0 := rfl
      rw [hval, map_zero, Finsupp.sum_zero_index] at heq
      omega
    · rw [if_neg hdiv] at hne
      exact absurd rfl hne
  have huX : ∀ (a : Σ d, ιX d) (k : ℤ), k ≤ 0 →
      (((t a).coeff (0 : DX)).coeff (0 : Idx(ιX, ιZ, r) →₀ ℕ)).coeff k = 0 := by
    intro a k hk
    rw [ht0 a]
    exact hpointX a k hk
  have huZ : ∀ (j : Fin (r - 1)) (i : Σ d, ιZ d) (k : ℤ), k ≤ 0 →
      (((s j i).coeff (0 : DX)).coeff (0 : Idx(ιX, ιZ, r) →₀ ℕ)).coeff k = 0 := by
    intro j i k hk
    rw [hsj0 j i]
    exact hpZ j i k hk
  have hparX : ∀ (a : Σ d, ιX d) (d : DX) (m : Idx(ιX, ιZ, r) →₀ ℕ) (k : ℤ),
      (((t a).coeff d).coeff m).coeff k ≠ 0 →
        (a.1 : ZMod 2) = (TauCeti.oddDegree p m : ZMod 2) := by
    intro a d m k hne
    by_cases hd : d = 0
    · subst hd
      have ht00 : ((t a).coeff (0 : DX)) =
          TauCeti.SuperMvPowerSeries.X p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) (.inl a) +
            TauCeti.SuperMvPowerSeries.C p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))
              (c (.inl a)) := by
        show ((gen (.inl a) + emb (c (.inl a))).coeff 0) = _
        rw [NovikovSeries.coeff_add, NovikovSeries.coeff_single_same,
          NovikovSeries.coeff_single_same]
      rw [ht00] at hne
      by_cases hm0 : m = 0
      · subst hm0
        rw [SuperMvPowerSeries.coeff_add,
          SuperMvPowerSeries.coeff_X_ne (fun h => (Finsupp.single_ne_zero).mpr one_ne_zero h.symm),
          SuperMvPowerSeries.coeff_zero_C, zero_add] at hne
        have hpars : (a.1 : ZMod 2) = 0 := by
          by_contra hz
          apply hne
          by_cases hk : k ≤ 0
          · exact hpointX a k hk
          · push_neg at hk
            by_contra hcc
            exact hz (hpar2 a.1 _ ((cil a k hcc).choose_spec.2))
        rw [map_zero]
        exact hpars
      · by_cases hm1 : m = Finsupp.single (.inl a) 1
        · subst hm1
          rw [SuperMvPowerSeries.coeff_add, SuperMvPowerSeries.coeff_X_same,
            SuperMvPowerSeries.coeff_C_of_ne_zero (Finsupp.single_ne_zero.mpr (one_ne_zero : (1 : ℕ) ≠ 0)),
            add_zero] at hne
          have hk0 : k = 0 := by
            by_contra hk0
            apply hne
            exact HahnSeries.coeff_single_of_ne hk0
          subst hk0
          rw [TauCeti.oddDegree_single]
          show (a.1 : ZMod 2) = ((if (a.1 : ZMod 2) = 1 then (1 : ℕ) else 0 : ℕ) : ZMod 2)
          by_cases h1 : (a.1 : ZMod 2) = 1
          · rw [if_pos h1]
            push_cast
            exact h1
          · rw [if_neg h1]
            push_cast
            exact hone_ne _ h1
        · exfalso
          apply hne
          rw [SuperMvPowerSeries.coeff_add, SuperMvPowerSeries.coeff_X_ne hm1,
            SuperMvPowerSeries.coeff_C_of_ne_zero hm0]
          simp
    · exfalso
      apply hne
      have e1 : (t a).coeff d = 0 := by
        show ((gen (.inl a) + emb (c (.inl a))).coeff d) = 0
        rw [NovikovSeries.coeff_add, NovikovSeries.coeff_single_of_ne hd,
          NovikovSeries.coeff_single_of_ne hd, add_zero]
      rw [e1]
      simp
  have hparZ : ∀ (j : Fin (r - 1)) (i : Σ d, ιZ d) (d : DX) (m : Idx(ιX, ιZ, r) →₀ ℕ) (k : ℤ),
      (((s j i).coeff d).coeff m).coeff k ≠ 0 →
        (i.1 : ZMod 2) = (TauCeti.oddDegree p m : ZMod 2) := by
    intro j i d m k hne
    by_cases hd : d = 0
    · subst hd
      rw [hs0 j i] at hne
      by_cases hm0 : m = 0
      · subst hm0
        rw [SuperMvPowerSeries.coeff_add,
          SuperMvPowerSeries.coeff_X_ne
            (fun h => (Finsupp.single_ne_zero).mpr one_ne_zero h.symm),
          SuperMvPowerSeries.coeff_zero_C, zero_add] at hne
        by_cases hk : k ≤ 0
        · exact absurd (hpZ j i k hk) hne
        · push_neg at hk
          have hk0 : k ≠ 0 := by omega
          have hks : k ≠ -(stride : ℤ) := by
            have h1 : (0 : ℤ) < (stride : ℤ) := by exact_mod_cast hs
            omega
          rw [HahnSeries.coeff_sub, HahnSeries.coeff_add,
            HahnSeries.coeff_single_of_ne hks, HahnSeries.coeff_single_of_ne hk0,
            add_zero, sub_zero] at hne
          obtain ⟨q, hqk, h3⟩ := csj j i k hne
          rw [map_zero]
          exact hpar2 i.1 q h3
      · by_cases hm1 : m = Finsupp.single (.inr ⟨i.1, j, i.2⟩) 1
        · subst hm1
          rw [SuperMvPowerSeries.coeff_add, SuperMvPowerSeries.coeff_X_same,
            SuperMvPowerSeries.coeff_C_of_ne_zero
              (Finsupp.single_ne_zero.mpr (one_ne_zero : (1 : ℕ) ≠ 0)),
            add_zero] at hne
          have hk0 : k = 0 := by
            by_contra hk0
            apply hne
            exact HahnSeries.coeff_single_of_ne hk0
          subst hk0
          rw [TauCeti.oddDegree_single]
          show (i.1 : ZMod 2) = ((if (i.1 : ZMod 2) = 1 then (1 : ℕ) else 0 : ℕ) : ZMod 2)
          by_cases h1 : (i.1 : ZMod 2) = 1
          · rw [if_pos h1]
            push_cast
            exact h1
          · rw [if_neg h1]
            push_cast
            exact hone_ne _ h1
        · exfalso
          apply hne
          rw [SuperMvPowerSeries.coeff_add, SuperMvPowerSeries.coeff_X_ne hm1,
            SuperMvPowerSeries.coeff_C_of_ne_zero hm0]
          rw [add_zero, HahnSeries.coeff_zero]
    · exfalso
      apply hne
      have e1 : (s j i).coeff d = 0 := by
        show ((gen (.inr ⟨i.1, j, i.2⟩) + emb _).coeff d) = 0
        rw [NovikovSeries.coeff_add, NovikovSeries.coeff_single_of_ne hd,
          NovikovSeries.coeff_single_of_ne hd, add_zero]
      rw [e1]
      simp
  -- degrees of the nonzero origin coefficients are constant and even on each block
  have hdegX : ∀ k, ∃ q, Even q ∧
      ∀ a : Σ d, ιX d, (((t a).coeff (0 : DX)).coeff (0 : Idx(ιX, ιZ, r) →₀ ℕ)).coeff k ≠ 0 →
        a.1 = q := by
    intro k
    by_cases hex : ∃ a : Σ d, ιX d, ((c (.inl a)).coeff k) ≠ 0
    · obtain ⟨a₀, ha₀⟩ := hex
      obtain ⟨q', hqk, h4⟩ := cil a₀ k ha₀
      have h5 : (0 : ℤ) ≤ 1 + q' := by
        have h6 : (0 : ℤ) ≤ ((a₀.1 : ℕ) : ℤ) := Int.natCast_nonneg _
        rw [h4] at h6
        omega
      refine ⟨a₀.1, ⟨(1 + q').toNat, ?_⟩, fun a ha => ?_⟩
      · have h6 : (1 + q').toNat + (1 + q').toNat = a₀.1 := by
          have h7 : ((1 + q').toNat : ℤ) = 1 + q' := Int.toNat_of_nonneg h5
          have h8 : ((a₀.1 : ℕ) : ℤ) = 2 * (1 + q') := by rw [h4]; ring
          have h9 : (((1 + q').toNat + (1 + q').toNat : ℕ) : ℤ) = ((a₀.1 : ℕ) : ℤ) := by
            rw [Int.natCast_add, h7, h8]; ring
          exact_mod_cast h9
        exact h6.symm
      · rw [ht0 a] at ha
        obtain ⟨q'', hqk', h1⟩ := cil a k ha
        have hqeq : q'' = q' := by
          have hs0z : (stride : ℤ) ≠ 0 := by
            have h1' : (0 : ℤ) < (stride : ℤ) := by exact_mod_cast hs
            omega
          have hT : (stride : ℤ) * q'' = (stride : ℤ) * q' := hqk'.symm.trans hqk
          exact mul_left_cancel₀ hs0z hT
        apply Int.natCast_inj.mp
        rw [h1, h4, hqeq]
    · refine ⟨0, ⟨0, rfl⟩, fun a ha => ?_⟩
      rw [ht0 a] at ha
      exact (hex ⟨a, ha⟩).elim
  have hdegZ : ∀ (j : Fin (r - 1)) (k : ℤ), ∃ q, Even q ∧
      ∀ a : Σ d, ιZ d, (((s j a).coeff (0 : DX)).coeff (0 : Idx(ιX, ιZ, r) →₀ ℕ)).coeff k ≠ 0 →
        a.1 = q := by
    intro j k
    by_cases hex : ∃ a : Σ d, ιZ d, (((s j a).coeff (0 : DX)).coeff (0 : Idx(ιX, ιZ, r) →₀ ℕ)).coeff k ≠ 0
    · obtain ⟨a₀, ha₀⟩ := hex
      have hk0 : k ≠ 0 := by
        intro hk
        rw [hk] at ha₀
        exact ha₀ (huZ j a₀ 0 (le_refl 0))
      have hks : k ≠ -(stride : ℤ) := by
        intro hk
        rw [hk] at ha₀
        have h1 : (0 : ℤ) < (stride : ℤ) := by exact_mod_cast hs
        have h0 : -(stride : ℤ) ≤ 0 := by omega
        exact ha₀ (huZ j a₀ (-(stride : ℤ)) h0)
      have hnec₀ : (c (.inr ⟨a₀.1, j, a₀.2⟩)).coeff k ≠ 0 := by
        have h := hsj0 j a₀
        rw [h] at ha₀
        rw [HahnSeries.coeff_sub, HahnSeries.coeff_add,
          HahnSeries.coeff_single_of_ne hks, HahnSeries.coeff_single_of_ne hk0,
          add_zero, sub_zero] at ha₀
        exact ha₀
      obtain ⟨q', hqk, h4⟩ := csj j a₀ k hnec₀
      have h5 : (0 : ℤ) ≤ 1 + q' := by
        have h6 : (0 : ℤ) ≤ ((a₀.1 : ℕ) : ℤ) := Int.natCast_nonneg _
        rw [h4] at h6
        omega
      refine ⟨a₀.1, ⟨(1 + q').toNat, ?_⟩, fun a ha => ?_⟩
      · have h6 : (1 + q').toNat + (1 + q').toNat = a₀.1 := by
          have h7 : ((1 + q').toNat : ℤ) = 1 + q' := Int.toNat_of_nonneg h5
          have h8 : ((a₀.1 : ℕ) : ℤ) = 2 * (1 + q') := by rw [h4]; ring
          have h9 : (((1 + q').toNat + (1 + q').toNat : ℕ) : ℤ) = ((a₀.1 : ℕ) : ℤ) := by
            rw [Int.natCast_add, h7, h8]; ring
          exact_mod_cast h9
        exact h6.symm
      · have h := hsj0 j a
        rw [h] at ha
        rw [HahnSeries.coeff_sub, HahnSeries.coeff_add,
          HahnSeries.coeff_single_of_ne hks, HahnSeries.coeff_single_of_ne hk0,
          add_zero, sub_zero] at ha
        have hnec : (c (.inr ⟨a.1, j, a.2⟩)).coeff k ≠ 0 := ha
        obtain ⟨q'', hqk', h1⟩ := csj j a k hnec
        have hqeq : q'' = q' := by
          have hs0z : (stride : ℤ) ≠ 0 := by
            have h1' : (0 : ℤ) < (stride : ℤ) := by exact_mod_cast hs
            omega
          have hT : (stride : ℤ) * q'' = (stride : ℤ) * q' := hqk'.symm.trans hqk
          exact mul_left_cancel₀ hs0z hT
        apply Int.natCast_inj.mp
        rw [h1, h4, hqeq]
    · refine ⟨0, ⟨0, rfl⟩, fun a ha => ?_⟩
      exact (hex ⟨a, ha⟩).elim
  -- positivity and finiteness of the ample energy on X curve classes
  have henX := BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite X.structureMap ampleX
  have hposX : ∀ x : DX, x ≠ 0 → 0 < e x := fun x hx => henX.1 x hx
  have hfinX : ∀ B : ℝ, {x : DX | e x < B}.Finite := fun B => henX.2 B
  -- the inclusion of the center into X pushes center curve classes to X curve classes
  let incl : cn.1.scheme ⟶ X.scheme := cn.2.1.hom.left ≫ I.subschemeι
  have hcommutes : incl ≫ X.structureMap = cn.1.structureMap := by
    rw [Category.assoc]
    exact Over.w cn.2.1.hom
  haveI : IsClosedImmersion incl := by dsimp only [incl]; infer_instance
  let hnip := Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numericalInclusionPushforward incl hcommutes
  have hp : ∀ k : Idx(ιX, ιZ, r), (deg k : ZMod 2) = p k := by
    rintro (i | ⟨d, l, z⟩) <;> exact Int.cast_natCast _
  have hexpDX : ∀ x : N₁[X.over], {d : DX | (d.val, (0 : ℤ)).1 = x}.Finite := by
    intro x
    exact Set.Subsingleton.finite (fun a ha b hb => Subtype.ext (ha.trans hb.symm))
  have h00X : ((0 : DX).val, (0 : ℤ)) = 0 := rfl
  have h0X : ∀ d : DX, ((d.val, (0 : ℤ)) : N₁[X.over] × ℤ).1 = 0 → d = 0 :=
    fun d hd => Subtype.ext hd
  have hexp_first : ∀ d : effectiveNumericalCurveClasses cn.1.structureMap,
      ((ex.2.2 d).1.1, (stride : ℤ) * (ex.2.2 d).2).1 = (hnip d).val := by
    intro d
    have h := congrArg Prod.fst
      (masterFourierNovikovExponents_center_fst_apply X I r hr codimension g d)
    simpa using h
  have hexpDZ : ∀ d : effectiveNumericalCurveClasses cn.1.structureMap,
      ((ex.2.2 d).1.1, (stride : ℤ) * (ex.2.2 d).2).1 ∈ DX := by
    intro d
    rw [hexp_first d]
    exact (hnip d).property
  have hexpZ : ∀ x : N₁[X.over],
      {d : effectiveNumericalCurveClasses cn.1.structureMap |
        ((ex.2.2 d).1.1, (stride : ℤ) * (ex.2.2 d).2).1 = x}.Finite := by
    intro x
    by_cases hx : ∃ β : DX, β.val = x
    · obtain ⟨β, hβ⟩ := hx
      have hset : {d : effectiveNumericalCurveClasses cn.1.structureMap |
            ((ex.2.2 d).1.1, (stride : ℤ) * (ex.2.2 d).2).1 = x} =
          {d | hnip d = β} := by
        ext d
        constructor
        · intro hd
          simp only [Set.mem_setOf_eq] at hd
          apply Subtype.ext
          rw [hexp_first d] at hd
          exact hd.trans hβ.symm
        · intro hd
          simp only [Set.mem_setOf_eq] at hd
          simp only [Set.mem_setOf_eq]
          rw [hexp_first d]
          rw [hd]
          exact hβ
      rw [hset]
      exact Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.finitePushforwardFibers incl hcommutes β
    · have hset : {d : effectiveNumericalCurveClasses cn.1.structureMap |
          ((ex.2.2 d).1.1, (stride : ℤ) * (ex.2.2 d).2).1 = x} = ∅ := by
        apply Set.Subset.antisymm
        · intro d hd
          simp only [Set.mem_setOf_eq] at hd
          exfalso
          apply hx
          refine ⟨hnip d, ?_⟩
          rw [hexp_first d] at hd
          exact hd
        · intro d hd
          cases hd
      rw [hset]
      exact Set.finite_empty
  have h00Z : ((ex.2.2 0).1.1, (stride : ℤ) * (ex.2.2 0).2) = 0 := by
    have h := (masterFourierNovikovExponents_center_eq_zero X I r hr codimension g).1
    rw [h]
    exact Prod.ext rfl (mul_zero _)
  have h0Z : ∀ d : effectiveNumericalCurveClasses cn.1.structureMap,
      ((ex.2.2 d).1.1, (stride : ℤ) * (ex.2.2 d).2).1 = 0 → d = 0 := by
    intro d hd
    have h2 : (ex.2.2 d).1 = 0 := by
      apply Prod.ext
      · exact hd
      · rw [masterFourierNovikovExponents_center_fst_apply X I r hr codimension g d]
        rfl
    exact (masterFourierNovikovExponents_center_eq_zero X I r hr codimension g).2 d h2
  have hbX' : ∀ a : Σ d, ιX d,
      ∃ x, base a = DirectSum.of _ ((fun a : Σ d, ιX d => a.1) a) x := by
    intro a
    exact ⟨bX a.1 a.2, hbase a⟩
  have hbZ' : ∀ a : Σ d, ιZ d,
      ∃ x, center a = DirectSum.of _ ((fun a : Σ d, ιZ d => a.1) a) x := by
    intro a
    refine ⟨(TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom (Point.continuousMap cn.2.1.hom)) a.1).hom (bZ a.1 a.2), ?_⟩
    rw [hcenter a, masterBorelSupportGysin_ordinaryCohomologyPullback_of
      (Point.continuousMap cn.2.1.hom) a.1 (bZ a.1 a.2)]
  haveI : Nonempty (Idx(ιX, ιZ, r)) := ⟨Sum.inl ⟨0, hUnitX.choose⟩⟩
  have hMzExists : ∀ j : Fin (r - 1),
      ∃ Mzj : Matrix (Σ d, ιZ d) (Σ d, ιZ d)
        (TauCeti.NovikovSeries
          (TauCeti.SuperMvPowerSeries p
            (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
              (LaurentSeries (LaurentPolynomial ℂ)))) DX e),
        IsDescendantMatrixEvaluation cn.1 center deg p DX e
          (fun d => ((ex.2.2 d).1.1, (stride : ℤ) * (ex.2.2 d).2))
          (fun d => Complex.exp (hScalar r j.val * ((ex.2.2 d).2 : ℂ))) (s j) Mzj :=
    fun j => isDescendantMatrixEvaluation_exists cn.1 center (fun a => a.1) hbZ' deg p hp DX e
      hposX hfinX (fun d => ((ex.2.2 d).1.1, (stride : ℤ) * (ex.2.2 d).2)) hexpDZ hexpZ h00Z h0Z
      (fun d => Complex.exp (hScalar r j.val * ((ex.2.2 d).2 : ℂ))) (s j) (huZ j) (hparZ j)
  choose MZ hMZ using hMzExists
  have hMXexists := isDescendantMatrixEvaluation_exists X base (fun a => a.1) hbX' deg p hp DX e
    hposX hfinX (fun d => (d.val, (0 : ℤ))) (fun d => by simpa using d.property) hexpDX h00X h0X
    (fun _ => 1) t huX hparX
  obtain ⟨MX, hMX⟩ := hMXexists
  -- the origin matrix of the X block is exp of the negative cup powers (already normalized)
  have hcupX : (Matrix.of fun i j => ∑ a, ((t a).coeff 0).coeff 0 *
        HahnSeries.C (base.repr (base a * base j) i)) =
      Matrix.of fun i j => ∑ a, c (.inl a) *
        HahnSeries.C (base.repr (base a * base j) i) := by
    apply Matrix.ext
    intro i j
    apply Finset.sum_congr rfl
    intro a _
    rw [ht0 a]
  have horiginX := isDescendantMatrixEvaluation_origin X base (fun a => a.1) hbX' deg p DX e hposX
    (fun d => (d.val, (0 : ℤ))) (fun d => by simpa using d.property) h00X h0X
    (fun _ => 1) rfl t huX hdegX MX hMX
  rw [hcupX] at horiginX
  have hcZ : ∀ l : Fin (r - 1),
      (fun d => Complex.exp (hScalar r l.val * ((ex.2.2 d).2 : ℂ))) 0 = 1 := by
    intro l
    show Complex.exp (hScalar r l.val * ((ex.2.2 0).2 : ℂ)) = 1
    rw [(masterFourierNovikovExponents_center_eq_zero X I r hr codimension g).1]
    simp
  -- the block matrix of the fundamental solution, inverted at the origin
  let R := 𝒮(p, e, LaurentSeries (LaurentPolynomial ℂ))
  let atZero (a : R) : R := TauCeti.NovikovSeries.single 0
    (TauCeti.SuperMvPowerSeries.C p
      (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ)) (LaurentSeries (LaurentPolynomial ℂ)))
      ((a.coeff (0 : DX)).coeff (0 : Idx(ιX, ιZ, r) →₀ ℕ)))
  let M : Matrix (Idx(ιX, ιZ, r)) (Idx(ιX, ιZ, r)) R := Matrix.of fun i j =>
    match i, j with
    | .inl a, .inl b => (Ring.inverse (MX.map atZero) * MX) a b
    | .inr ⟨d, l, a⟩, .inr ⟨d', l', b⟩ =>
        if l = l' then (Ring.inverse ((MZ l).map atZero) * MZ l) ⟨d, a⟩ ⟨d', b⟩ else 0
    | _, _ => 0
  have hmatch : ∀ i j, M i j = match i, j with
      | .inl a, .inl b => (Ring.inverse (MX.map atZero) * MX) a b
      | .inr ⟨d, l, a⟩, .inr ⟨d', l', b⟩ =>
          if l = l' then (Ring.inverse ((MZ l).map atZero) * MZ l) ⟨d, a⟩ ⟨d', b⟩ else 0
      | _, _ => 0 := by
    rintro (a | ⟨d, l, a⟩) (b | ⟨d', l', b⟩) <;> rfl
  -- assemble the reconstruction input series
  refine ⟨coords, Ψ, M, ?_⟩
  refine (iritaniReconstructionInputSeries_def X I r hr codimension g ampleX ampleW h
    bX bZ hUnitX hUnitZ frame P one hOne hP bXt coords Ψ M).mpr ⟨curve, hcurve, hfam,
      ⟨A, B, C, Aθ, Φθ, ΨW, Tθ, Vθ, hcomp, hTθ, hVinv, hAθ, hΦX, hΦZ, hAunit, hloop, hΨ⟩,
      ⟨base, center, hbase, hcenter, MX, MZ, hMX, fun j => hMZ j,
        ⟨horiginX.1, fun i j k z => horiginX.2 i j k z⟩,
        fun l => ?_, hmatch⟩⟩
  · have horiginZ := isDescendantMatrixEvaluation_origin cn.1 center (fun a => a.1) hbZ' deg p DX e
      hposX (fun d => ((ex.2.2 d).1.1, (stride : ℤ) * (ex.2.2 d).2)) hexpDZ h00Z h0Z
      (fun d => Complex.exp (hScalar r l.val * ((ex.2.2 d).2 : ℂ))) (hcZ l)
      (s l) (huZ l) (hdegZ l) (MZ l) (hMZ l)
    exact ⟨horiginZ.1, fun i j k z => horiginZ.2 i j k z⟩

end HodgeAtoms
