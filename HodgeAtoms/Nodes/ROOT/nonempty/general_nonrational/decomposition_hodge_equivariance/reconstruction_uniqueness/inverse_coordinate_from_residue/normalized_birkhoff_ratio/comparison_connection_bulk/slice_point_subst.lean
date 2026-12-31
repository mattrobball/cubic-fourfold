module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.«def».iritani.coordinate_inverse
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_connection_data
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_blowup_map
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_base_map
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_master_coordinates
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.quantum
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
import HodgeAtoms.Nodes.«def».iritani.finite_slice_blowup_map.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_base_map.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_center_map.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series
import HodgeAtoms.Nodes.«def».iritani.admissible_coordinate_inverse.api
import HodgeAtoms.Nodes.«def».iritani.novikov_super_stretch
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.origin
import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution.unique_output
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.tangent_grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_substitution_ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_bounds
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.source_comparison.cohomology_bases
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.slice_bulk_ramified_repr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.slice_bulk_center_ramified_repr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.slice_ramified_inverse_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.slice_translated_loop_coeff
public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj DirectSum BigOperators Classical AlgebraicGeometry ContDiff Manifold TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward
open TauCeti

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

/-- Simultaneous transport of the three restricted points by the ramified inverse. -/
@[blueprint "HodgeAtoms.iritaniComparison_slice_point_subst"]
theorem iritaniComparison_slice_point_subst
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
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
    let IX := Σ d, ιX d
    let IZ := Σ d, ιZ d
    let p : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
    let deg : K → ℤ := Sum.elim (fun i => i.1) (fun i => i.1)
    let uX := hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let uZ := hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let cn := masterCenterNormalData X I r hr codimension
    let maps := finiteSliceNormalizedSeries X I r hr codimension g h bX bZ uX uZ N
      frame.basis one frame.degree hOne frame.homogeneous P hP bXt ampleW
    let target := Sum.elim maps.2.1 (fun i : Σ d, Fin (r - 1) × ιZ d =>
      maps.2.2 i.2.1 ⟨i.1, i.2.2⟩)
    let Wdeg := (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1
    let eW := masterEffectiveEnergy X.over I r hr codimension g
      (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ampleW
    let stride : ℕ := if Even r then 1 else 2
    let sRam : ℤ := (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ)
    let S₀W := 𝒮(p,eW,LaurentSeries ℂ)
    let RW := 𝒮(p,eW,LaurentSeries (LaurentPolynomial ℂ))
    let coefW (a : RW) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
    let L := (N₁[X.over] × (Fin 3 → ℤ)) × ℤ
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let HY := OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ
    let HZ := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
    let φX (i : IX) : HX := DirectSum.of _ i.1 (bX i.1 i.2)
    let φZ (i : IZ) : HZ := ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
      (DirectSum.of _ i.1 (bZ i.1 i.2))
    let aExp : N₁[X.over] × (Fin 3 → ℤ) := (0, ![0, -1, 1])
    let τY_slice (l : L) (m : K →₀ ℕ) : HY :=
      if l.1 ∈ Wdeg ∧ sRam ∣ l.2 then
        finiteSliceBlowupMap X I r hr codimension g h bX bZ uX uZ N frame.basis frame.degree P
          inferInstance inferInstance (l.1 + (l.2 / sRam) • aExp) m
      else 0
    let τX_slice (l : L) (m : K →₀ ℕ) : HX :=
      if l.1 ∈ Wdeg ∧ sRam ∣ l.2 then
        finiteSliceBaseMap X I r hr codimension g h bX bZ uX uZ N frame.basis frame.degree P
          inferInstance inferInstance (l.1 + (l.2 / sRam) • aExp) m
      else 0
    let τZ_slice (j : Fin (r - 1)) (l : L) (m : K →₀ ℕ) : HZ :=
      if l.1 ∈ Wdeg ∧ (stride : ℤ) ∣ l.2 then
        letI : IsIntegral X.over.left := X.isIntegral
        letI : Smooth X.over.hom := X.smooth
        letI : ModObj (Torus).X W[X.over,I] := g.action
        letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
          CategoryTheory.Hom.mulAction (𝟙_ (Over S))
        letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
          MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
        letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
        letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
          Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
        finiteSliceRestrictionCoefficient p
          (finiteSliceMasterCoordinates X I r hr codimension g h bX bZ uX uZ N frame.basis)
          ((P.center j).primary (l.1, l.2 / (stride : ℤ))) m
      else 0
    (∀ i, bXt i = finiteSliceKirwanClasses X I r hr codimension g h bX bZ uX uZ i) →
    ∀ (Tθ Vθ V0 U0 UW0 : K → S₀W),
    (∀ i d m k, (((Tθ i).coeff d).coeff m).coeff k =
      if (stride : ℤ) ∣ k then (((maps.1 i).coeff d).coeff m).coeff (k / stride) else 0) →
    IsAdmissibleCoordinateInverse p eW Tθ Vθ →
    IsAdmissibleCoordinateInverse p eW maps.1 V0 →
    (∀ i, NovikovSuperSubstitution p eW V0 (target i) (U0 i)) →
    (∀ i d m k, (((UW0 i).coeff d).coeff m).coeff k =
      if (stride : ℤ) ∣ k then (((U0 i).coeff d).coeff m).coeff (k / stride) else 0) →
    let point (i : K) (l : L) (m : K →₀ ℕ) : ℂ :=
      if hl : l.1 ∈ Wdeg then (((UW0 i).coeff ⟨l.1, hl⟩).coeff m).coeff l.2 else 0
    let τY (l : L) (m : K →₀ ℕ) : HY := if l = 0 then ∑ a, if m = Finsupp.single a 1 then bXt a else 0 else 0
    let τX (l : L) (m : K →₀ ℕ) : HX := ∑ i, point (.inl i) l m • φX i
    let τZ (j : Fin (r - 1)) (l : L) (m : K →₀ ℕ) : HZ :=
      ∑ i : IZ, point (.inr ⟨i.1, j, i.2⟩) l m • φZ i +
        (if l = (0, -(stride : ℤ)) ∧ m = 0 then (((r - 1 : ℕ) : ℂ) * lambdaPhase r j.val) • 1 else 0) -
        (if l = 0 ∧ m = 0 then ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
          (masterCenterBranchShift X I r hr codimension j) else 0)
    ∃ (σ : RW →+* RW)
      (τY_slice_RW τY_RW : K → RW)
      (τX_slice_RW τX_RW : IX → RW)
      (τZ_slice_RW τZ_RW : Fin (r - 1) → IZ → RW),
      (∀ f, IsLoopBulkSubstitution p eW Vθ f (σ f)) ∧
      (∀ i, ((Vθ i).coeff 0).coeff 0 = 0) ∧
      (∀ i d m, ((Vθ i).coeff d).coeff m ≠ 0 → (TauCeti.oddDegree p m : ZMod 2) = p i) ∧
      (∀ i d m k z, coefW (τY_slice_RW i) d m k z =
          if z = 0 ∧ TauCeti.OddSquarefree p m then bXt.repr (τY_slice (d.val, k) m) i else 0) ∧
      (∀ i d m k z, coefW (τY_RW i) d m k z =
          if z = 0 ∧ TauCeti.OddSquarefree p m then bXt.repr (τY (d.val, k) m) i else 0) ∧
      (∀ i, σ (τY_slice_RW i) = τY_RW i) ∧
      (∀ i d m k z, coefW (τX_slice_RW i) d m k z =
          if z = 0 ∧ TauCeti.OddSquarefree p m then (bX i.1).repr ((τX_slice (d.val, k) m) i.1) i.2 else 0) ∧
      (∀ i d m k z, coefW (τX_RW i) d m k z =
          if z = 0 ∧ TauCeti.OddSquarefree p m then (bX i.1).repr ((τX (d.val, k) m) i.1) i.2 else 0) ∧
      (∀ i, σ (τX_slice_RW i) = τX_RW i) ∧
      (∀ t i d m k z, coefW (τZ_slice_RW t i) d m k z =
          if z = 0 ∧ TauCeti.OddSquarefree p m then
            (bZ i.1).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
              (τZ_slice t (d.val, k) m)) i.1) i.2 else 0) ∧
      (∀ t i d m k z, coefW (τZ_RW t i) d m k z =
          if z = 0 ∧ TauCeti.OddSquarefree p m then
            (bZ i.1).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
              (τZ t (d.val, k) m)) i.1) i.2 else 0) ∧
      (∀ t i, σ (τZ_slice_RW t i) = τZ_RW t i) := by
  intro K IX IZ p deg uX uZ Xt cn maps target Wdeg eW stride sRam S₀W RW coefW L HX HY HZ φX φZ
    aExp τY_slice τX_slice τZ_slice hXt
    Tθ Vθ V0 U0 UW0 hTθ hAdmθ hAdm0 hNsub hUW point τY τX τZ
  classical
  have he_pos := masterEffectiveEnergy_pos_and_finite X.over I r hr codimension
    ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g ampleW
  have hstride_pos_nat : 0 < stride := by
    by_cases h : Even r <;> simp [stride, h]
  obtain ⟨hzero, hpar, hram, _⟩ := slice_ramified_inverse_data X I r hr codimension g ampleW h
    bX bZ hUnitX hUnitZ frame P one hOne hP bXt hXt Tθ Vθ V0 U0 hTθ hAdmθ hAdm0 hNsub
  obtain ⟨hy, hx⟩ := slice_bulk_ramified_repr X I r hr codimension g ampleW h
    bX bZ hUnitX hUnitZ frame P one hOne hP bXt
  have hzCenter := slice_bulk_center_ramified_repr X I r hr codimension g ampleW h
    bX bZ hUnitX hUnitZ frame P one hOne hP bXt
  obtain ⟨σ, hσ⟩ := loopBulkSubstitution_ringHom p eW he_pos.1 he_pos.2 Vθ hzero hpar
  choose Y Y' hY hY' hYY using fun i =>
    exists_isLoopBulkSubstitution_of_novikovSuperSubstitution p eW Vθ (Tθ i) _
      ((isAdmissibleCoordinateInverse_iff ..).mp hAdmθ i).2.1
  choose A A' hA hA' hAA using fun i : IX =>
    slice_translated_loop_coeff p eW he_pos.1 he_pos.2 stride hstride_pos_nat V0 Vθ
      (target (.inl i)) _ _ (hNsub (.inl i)) hram (hUW (.inl i)) hzero σ hσ 0 0
  let cZ_hj (t : Fin (r - 1)) (i : IZ) : ℂ :=
    (bZ i.1).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
      (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
        (masterCenterBranchShift X I r hr codimension t))) i.1) i.2
  let cZ_ph (t : Fin (r - 1)) (i : IZ) : ℂ :=
    (bZ i.1).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
      ((((r - 1 : ℕ) : ℂ) * lambdaPhase r t.val) • (1 : HZ))) i.1) i.2
  choose B B' hB hB' hBB using fun t (i : IZ) =>
    slice_translated_loop_coeff p eW he_pos.1 he_pos.2 stride hstride_pos_nat V0 Vθ
      (target (.inr ⟨i.1,t,i.2⟩)) _ _ (hNsub _) hram (hUW _) hzero σ hσ (cZ_ph t i) (cZ_hj t i)
  refine ⟨σ, Y, Y', A, A', B, B', hσ, hzero, hpar, ?_, ?_, ?_, ?_, ?_, hAA, ?_, ?_, hBB⟩
  · intro i d m k z
    rw [show coefW (Y i) d m k z = _ from hY i d m k z, hTθ, hy]
    by_cases hs : OddSquarefree p m
    · simp only [hs, and_true]
      rfl
    · have hv := (hTθ i d m k).trans (hy i d m k)
      rw [← hv, SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hs,
        HahnSeries.coeff_zero]
      simp [hs]
  · intro i d m k z
    rw [show coefW (Y' i) d m k z = _ from hY' i d m k z]
    by_cases hz : z = 0
    · by_cases hsq : OddSquarefree p m
      · rw [ite_eq_left hz, ite_eq_left ⟨hz, hsq⟩]
        dsimp only [τY]
        by_cases hd : d = 0
        · subst hd
          rw [NovikovSeries.coeff_single_same]
          by_cases hm : m = Finsupp.single i 1
          · subst hm
            rw [SuperMvPowerSeries.coeff_X_same]
            by_cases hk : k = 0
            · subst hk
              have h0eq : (((0 : Wdeg).val, (0 : ℤ)) : L) = 0 := rfl
              rw [HahnSeries.coeff_one, ite_eq_left rfl, ite_eq_left h0eq, map_sum, Finsupp.finsetSum_apply]
              rw [Finset.sum_eq_single i]
              · rw [ite_eq_left rfl, Module.Basis.repr_self, Finsupp.single_eq_same]
              · intro a _ ha
                rw [ite_eq_right (fun h => ha (Finsupp.single_left_injective one_ne_zero h).symm),
                  map_zero, Finsupp.zero_apply]
              · intro h; exact absurd (Finset.mem_univ i) h
            · have hne0 : (((0 : Wdeg).val, k) : L) ≠ 0 := fun h => hk (congrArg Prod.snd h)
              rw [HahnSeries.coeff_one, ite_eq_right hk, ite_eq_right hne0, map_zero, Finsupp.zero_apply]
          · rw [SuperMvPowerSeries.coeff_X_ne hm, HahnSeries.coeff_zero]
            by_cases h0 : (((0 : Wdeg).val, k) : L) = 0
            · rw [ite_eq_left h0, map_sum, Finsupp.finsetSum_apply]
              symm; refine Finset.sum_eq_zero fun a _ => ?_
              by_cases hma : m = Finsupp.single a 1
              · rw [ite_eq_left hma, Module.Basis.repr_self,
                  Finsupp.single_eq_of_ne (fun h => hm (hma.trans (congrArg (fun j => Finsupp.single j 1) h.symm)))]
              · rw [ite_eq_right hma, map_zero, Finsupp.zero_apply]
            · rw [ite_eq_right h0, map_zero, Finsupp.zero_apply]
        · have hne0 : ((d.val, k) : L) ≠ 0 := fun h => hd (Subtype.ext (congrArg Prod.fst h))
          rw [NovikovSeries.coeff_single_of_ne hd, SuperMvPowerSeries.coeff_zero,
            HahnSeries.coeff_zero, ite_eq_right hne0, map_zero, Finsupp.zero_apply]
      · rw [ite_eq_left hz, ite_eq_right (fun hc => hsq hc.2),
          SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hsq, HahnSeries.coeff_zero]
    · rw [ite_eq_right hz, ite_eq_right (fun hc => hz hc.1)]
  · exact fun i => IsLoopBulkSubstitution_unique_output p eW Vθ (Y i) _ _ (hσ _) (hYY i)
  · intro i d m k z
    have he := hA i d m k z
    dsimp only [target, Sum.elim] at he
    rw [hx] at he
    simpa only [ite_self, sub_zero, add_zero] using he
  · intro i d m k z
    obtain ⟨b, hb, hrepr⟩ := exists_directSum_basis bX
    have he : (bX i.1).repr ((τX (d.val,k) m) i.1) i.2 =
        (((UW0 (.inl i)).coeff d).coeff m).coeff k := by
      rw [← hrepr]
      dsimp only [τX, φX]
      simp only [← hb, Module.Basis.repr_sum_self, point]
      rw [dite_eq_left d.property]
    rw [he]
    simpa only [ite_self, sub_zero, add_zero] using hA' i d m k z
  · intro t i d m k z
    have he := hB t i d m k z
    dsimp only [target, Sum.elim] at he
    rw [hzCenter] at he
    refine he.trans ?_
    split
    · have cancel (a b c : ℂ) : a + b - c + (c - b) = a := by ring
      have hdec : Classical.propDecidable (d = 0) = (inferInstance : Decidable (d = 0)) :=
        Subsingleton.elim _ _
      have hdecK : (fun a b : K => LinearOrder.toDecidableEq a b) = (inferInstance : DecidableEq K) :=
        Subsingleton.elim _ _
      rw [hdec, hdecK]
      exact cancel ((bZ i.1).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
        (τZ_slice t (d.val,k) m)) i.1) i.2)
        (if d = 0 ∧ k = 0 ∧ m = 0 then cZ_hj t i else 0)
        (if d = 0 ∧ k = -(stride : ℤ) ∧ m = 0 then cZ_ph t i else 0)
    · rfl
  · intro t i d m k z
    refine (hB' t i d m k z).trans ?_
    split
    · obtain ⟨b, hb, hrepr⟩ := exists_directSum_basis bZ
      let bz : Module.Basis IZ ℂ HZ := b
      have hinv : ∀ x : HZ, ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv) x = x :=
        comparison_center_inv_pullback X I r hr codimension
      have hhom : ∀ x : HZ, ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom) x = x :=
        masterCenterNormalData_pullback_apply X I r hr codimension
      have he (j : ℤ) : ((d.val,k) : L) = (0,j) ∧ m = 0 ↔ d = 0 ∧ k = j ∧ m = 0 := by
        constructor
        · rintro ⟨h, hm⟩
          exact ⟨Subtype.ext (congrArg Prod.fst h), congrArg Prod.snd h, hm⟩
        · rintro ⟨rfl,rfl,rfl⟩
          exact ⟨rfl,rfl⟩
      have he0 : ((d.val,k) : L) = 0 ∧ m = 0 ↔ d = 0 ∧ k = 0 ∧ m = 0 := he 0
      let v : HZ := (((r - 1 : ℕ) : ℂ) * lambdaPhase r t.val) • 1
      let y : HZ := ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
        (masterCenterBranchShift X I r hr codimension t)
      have hv : cZ_ph t i = bz.repr v i := by
        dsimp only [cZ_ph]
        rw [hinv]
        exact (hrepr v i).symm
      have hy' : cZ_hj t i = bz.repr y i := by
        dsimp only [cZ_hj]
        rw [hinv]
        exact (hrepr y i).symm
      have hpz (j : IZ) : φZ j = bz j := by
        dsimp only [φZ]
        exact (hhom (DirectSum.of _ j.1 (bZ j.1 j.2))).trans (hb j).symm
      have hp (j : IZ) : point (.inr ⟨j.1,t,j.2⟩) (d.val,k) m =
          (((UW0 (.inr ⟨j.1,t,j.2⟩)).coeff d).coeff m).coeff k := by
        dsimp only [point]
        rw [dite_eq_left d.property]
      rw [hinv, hv, hy']
      have hbz : bz.repr (τZ t (d.val,k) m) i = _ := hrepr (τZ t (d.val,k) m) i
      refine Eq.trans ?_ hbz
      dsimp only
      dsimp only [τZ]
      simp only [he0, he (-(stride : ℤ)), map_sub, map_add, Finsupp.sub_apply, Finsupp.add_apply,
        hpz, Module.Basis.repr_sum_self, hp]
      split_ifs <;> simp [v,y] <;> ring
    · rfl

end HodgeAtoms
