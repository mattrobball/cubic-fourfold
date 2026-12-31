module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.«def».iritani.coordinate_inverse
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_connection_data
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_blowup_map
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_base_map
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_master_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.source_comparison.cohomology_bases
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_bounds
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.center_fourier_columns.center_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.slice_bulk_ramified_repr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.slice_bulk_center_ramified_repr
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.degrees
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.origin
import HodgeAtoms.Nodes.«def».iritani.admissible_coordinate_inverse.api
import HodgeAtoms.Nodes.«def».iritani.master_center_branch_transform.api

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

local notation "Idx(" a "," b "," r ")" => (Σ q, a q) ⊕ (Σ q, Fin (r - 1) × b q)
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- Support, cohomological parity, and nonpositive-order origin vanishing for the base and center
slice and target bulk points. -/
@[blueprint "HodgeAtoms.slice_bulk_branch_parity_origin"]
theorem slice_bulk_branch_parity_origin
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
    let cn := masterCenterNormalData X I r hr codimension
    let maps := finiteSliceNormalizedSeries X I r hr codimension g h bX bZ uX uZ N
      frame.basis one frame.degree hOne frame.homogeneous P hP bXt ampleW
    let target := Sum.elim maps.2.1 (fun i : Σ d, Fin (r - 1) × ιZ d =>
      maps.2.2 i.2.1 ⟨i.1, i.2.2⟩)
    let Wdeg := (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1
    let eW := masterEffectiveEnergy X.over I r hr codimension g
      (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ampleW
    let stride : ℕ := if Even r then 1 else 2
    let S₀W := 𝒮(p,eW,LaurentSeries ℂ)
    let L := (N₁[X.over] × (Fin 3 → ℤ)) × ℤ
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let HZ := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
    let φX (i : IX) : HX := DirectSum.of _ i.1 (bX i.1 i.2)
    let φZ (i : IZ) : HZ := ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
      (DirectSum.of _ i.1 (bZ i.1 i.2))
    (∀ i, bXt i = finiteSliceKirwanClasses X I r hr codimension g h bX bZ uX uZ i) →
    ∀ V U UW : K → S₀W, IsAdmissibleCoordinateInverse p eW maps.1 V →
    (∀ i, NovikovSuperSubstitution p eW V (target i) (U i)) →
    (∀ i d m k, (((UW i).coeff d).coeff m).coeff k =
      if (stride : ℤ) ∣ k then (((U i).coeff d).coeff m).coeff (k / stride) else 0) →
    let point (i : K) (l : L) (m : K →₀ ℕ) : ℂ :=
      if hl : l.1 ∈ Wdeg then (((UW i).coeff ⟨l.1, hl⟩).coeff m).coeff l.2 else 0
    let τX (l : L) (m : K →₀ ℕ) : HX := ∑ i, point (.inl i) l m • φX i
    let τZ (j : Fin (r - 1)) (l : L) (m : K →₀ ℕ) : HZ :=
      ∑ i : IZ, point (.inr ⟨i.1, j, i.2⟩) l m • φZ i +
        (if l = (0, -(stride : ℤ)) ∧ m = 0 then (((r - 1 : ℕ) : ℂ) * lambdaPhase r j.val) • 1 else 0) -
        (if l = 0 ∧ m = 0 then ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
          (masterCenterBranchShift X I r hr codimension j) else 0)
    let sRam : ℤ := (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ)
    let aExp : N₁[X.over] × (Fin 3 → ℤ) := (0, ![0, -1, 1])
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
    (∀ k : ℤ, k ≤ 0 → τX (((0 : N₁[X.over] × (Fin 3 → ℤ)), k) : L) 0 = 0) →
    (∀ (t : Fin (r - 1)) (k : ℤ), k ≤ 0 → τZ t (((0 : N₁[X.over] × (Fin 3 → ℤ)), k) : L) 0 = 0) →
    (∀ l m, l.1 ∉ Wdeg → τX_slice l m = 0) ∧
    (∀ l m, l.1 ∉ Wdeg → τX l m = 0) ∧
    (∀ t l m, l.1 ∉ Wdeg → τZ_slice t l m = 0) ∧
    (∀ t l m, l.1 ∉ Wdeg → τZ t l m = 0) ∧
    (∀ l m q, (τX_slice l m) q ≠ 0 → (Odd q ↔ Odd (m.sum fun i e => (e : ℤ) * deg i))) ∧
    (∀ t l m q, (τZ_slice t l m) q ≠ 0 → (Odd q ↔ Odd (m.sum fun i e => (e : ℤ) * deg i))) ∧
    (∀ k : ℤ, k ≤ 0 → τX_slice ((0 : N₁[X.over] × (Fin 3 → ℤ)), k) 0 = 0) ∧
    (∀ (t : Fin (r - 1)) (k : ℤ), k ≤ 0 → τZ_slice t ((0 : N₁[X.over] × (Fin 3 → ℤ)), k) 0 = 0) := by
  classical
  intro K IX IZ p deg uX uZ cn maps target Wdeg eW stride S₀W L HX HZ φX φZ
  intro hXt V U UW hAdm0 hNsub hUW point τX τZ sRam aExp τX_slice τZ_slice
  intro hτX_origin hτZ_origin
  have hinv_pb : ∀ x : HZ, ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv) x = x :=
    comparison_center_inv_pullback X I r hr codimension
  have hhom_pb : ∀ x, ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom) x = x :=
    masterCenterNormalData_pullback_apply X I r hr codimension
  obtain ⟨BX_sig, hBX_sig_val, -⟩ := exists_directSum_basis bX
  obtain ⟨BZ_sig_raw, hBZ_sig_val, hBZ_sig_repr⟩ := exists_directSum_basis bZ
  let BZ_sig : Module.Basis IZ ℂ HZ := BZ_sig_raw
  have hen := masterEffectiveEnergy_pos_and_finite X.over I r hr codimension
    ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g ampleW
  have hstride_pos_nat : 0 < stride := by
    by_cases hE : Even r <;> simp [stride, hE]
  have hstride_pos : (0 : ℤ) < (stride : ℤ) := by exact_mod_cast hstride_pos_nat
  have h2Z : (2 : ZMod 2) = 0 := rfl
  have hnegZ : ∀ x : ZMod 2, -x = x := by decide
  have hdeg_mod2 : ∀ α : K, (deg α : ZMod 2) = p α := fun α => by
    cases α with
    | inl i => simp [deg, p]
    | inr i => simp [deg, p]
  obtain ⟨-, hτX_slice_repr⟩ :=
    slice_bulk_ramified_repr X I r hr codimension g ampleW h bX bZ hUnitX hUnitZ
      frame P one hOne hP bXt
  have hτZ_slice_repr : ∀ (t : Fin (r - 1)) (i : IZ) (d : Wdeg) (m : K →₀ ℕ) (k : ℤ),
      (if (stride : ℤ) ∣ k then (((maps.2.2 t i).coeff d).coeff m).coeff (k / stride) else 0) =
        (bZ i.1).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
          (τZ_slice t (d.val, k) m)) i.1) i.2 +
        (if d = 0 ∧ k = 0 ∧ m = 0 then
          (bZ i.1).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
            (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
              (masterCenterBranchShift X I r hr codimension t))) i.1) i.2
        else 0) -
        (if d = 0 ∧ k = -(stride : ℤ) ∧ m = 0 then
          (bZ i.1).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
            ((((r - 1 : ℕ) : ℂ) * lambdaPhase r t.val) • (1 : HZ))) i.1) i.2
        else 0) :=
    slice_bulk_center_ramified_repr X I r hr codimension g ampleW h bX bZ hUnitX hUnitZ
      frame P one hOne hP bXt
  have hhom := finiteSliceNormalizedSeries_homogeneous X I r hr codimension g h bX bZ uX uZ N
    frame.basis one frame.degree hOne frame.homogeneous P hP bXt hXt ampleW
  let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
  let sliceDeg : K → ℤ := Sum.elim (fun i : Σ q, ιX q => (i.1 : ℤ))
    (fun i : Σ q, Fin (r - 1) × ιZ q => (i.1 : ℤ) + 2 * (i.2.1.val : ℤ) + 2)
  have hslice_mod2 : ∀ α : K, (sliceDeg α : ZMod 2) = p α := fun α => by
    cases α with
    | inl i => simp [sliceDeg, p]
    | inr i =>
      change (((i.1 : ℤ) + 2 * (i.2.1.val : ℤ) + 2 : ℤ) : ZMod 2) = (i.1 : ZMod 2)
      push_cast
      rw [h2Z, zero_mul, add_zero, add_zero]
  have hodd_sum_mod2 : ∀ (n : K →₀ ℕ),
      ((n.sum fun α e => (e : ℤ) * (2 - sliceDeg α) : ℤ) : ZMod 2) = (TauCeti.oddDegree p n : ZMod 2) := by
    intro n
    rw [Finsupp.sum, TauCeti.oddDegree_apply, Finsupp.sum]
    push_cast
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [hslice_mod2, h2Z, zero_sub, hnegZ]
    by_cases hpa : p α = 1
    · rw [ite_eq_left hpa, hpa, mul_one]
    · have hpa0 : p α = 0 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (p α) |>.resolve_right hpa
      rw [ite_eq_right hpa, hpa0, mul_zero]
  have hdeg_eq_to_par : ∀ (i : K) (d : Wdeg) (n : K →₀ ℕ) (k : ℤ),
      lat.1.2.2.2 d.val - 2 * k + n.sum (fun α e => (e : ℤ) * (2 - sliceDeg α)) = 2 - deg i →
      (TauCeti.oddDegree p n : ZMod 2) = p i := by
    intro i d n k heq
    have hge : Even (lat.1.2.2.2 d.val) :=
      equivariantCurveLattice_degree_even (R := ℂ) (X := X.over) I r hr codimension _ g d.val
    have hgr2 : ((lat.1.2.2.2 d.val : ℤ) : ZMod 2) = 0 := by
      rcases hge with ⟨t, ht⟩; rw [ht, ← two_mul]; push_cast; rw [h2Z, zero_mul]
    have hcon := congrArg (fun z : ℤ => (z : ZMod 2)) heq
    rw [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_sub, Int.cast_ofNat,
      hgr2, h2Z, zero_mul, sub_zero, zero_add, hodd_sum_mod2, hdeg_mod2, zero_sub, hnegZ] at hcon
    exact hcon
  have hodd_m_iff : ∀ (m : K →₀ ℕ) (q : ℕ),
      (TauCeti.oddDegree p m : ZMod 2) = (q : ZMod 2) →
      (Odd q ↔ Odd (m.sum fun i e => (e : ℤ) * deg i)) := by
    intro m q hmod
    have hsum_z2 : ((m.sum fun i e => (e : ℤ) * deg i : ℤ) : ZMod 2) = (TauCeti.oddDegree p m : ZMod 2) := by
      rw [Finsupp.sum, TauCeti.oddDegree_apply, Finsupp.sum]; push_cast
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [hdeg_mod2]
      by_cases hpa : p α = 1
      · rw [ite_eq_left hpa, hpa, mul_one]
      · have hpa0 : p α = 0 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (p α) |>.resolve_right hpa
        rw [ite_eq_right hpa, hpa0, mul_zero]
    rw [← ZMod.natCast_eq_one_iff_odd, ← hmod, ← hsum_z2]
    constructor
    · intro h1
      rcases Int.even_or_odd (m.sum fun i e => (e : ℤ) * deg i) with ⟨t, ht⟩ | ho
      · exfalso; rw [ht, ← two_mul] at h1; push_cast at h1; rw [h2Z, zero_mul] at h1; exact zero_ne_one h1
      · exact ho
    · intro ⟨t, ht⟩
      rw [ht]; push_cast; rw [h2Z, zero_mul, zero_add]
  have hτX_slice_supp : ∀ l m, l.1 ∉ Wdeg → τX_slice l m = 0 := fun l m hl => by
    dsimp only [τX_slice]; rw [ite_eq_right (fun hc => hl hc.1)]
  have hτZ_slice_supp : ∀ t l m, l.1 ∉ Wdeg → τZ_slice t l m = 0 := fun t l m hl => by
    dsimp only [τZ_slice]; rw [ite_eq_right (fun hc => hl hc.1)]
  have hτX_supp : ∀ l m, l.1 ∉ Wdeg → τX l m = 0 := fun l m hl => by
    dsimp only [τX]; refine Finset.sum_eq_zero fun i _ => ?_
    dsimp only [point]; rw [dite_eq_right hl, zero_smul]
  have hτZ_supp : ∀ t l m, l.1 ∉ Wdeg → τZ t l m = 0 := fun t l m hl => by
    dsimp only [τZ]
    have h1 : (∑ i : IZ, point (.inr ⟨i.1, t, i.2⟩) l m • φZ i) = 0 :=
      Finset.sum_eq_zero fun i _ => by dsimp only [point]; rw [dite_eq_right hl, zero_smul]
    have h2 : ¬ (l = (0, -(stride : ℤ)) ∧ m = 0) := fun hc => hl (by rw [hc.1]; exact Wdeg.zero_mem)
    have h3 : ¬ (l = 0 ∧ m = 0) := fun hc => hl (by rw [hc.1]; exact Wdeg.zero_mem)
    rw [h1, ite_eq_right h2, ite_eq_right h3]; simp
  have hτX_slice_par : ∀ l m q, (τX_slice l m) q ≠ 0 →
      (Odd q ↔ Odd (m.sum fun i e => (e : ℤ) * deg i)) := by
    intro ⟨l1, k⟩ m q hne
    have hl1 : l1 ∈ Wdeg := by by_contra h; exact hne (by rw [hτX_slice_supp _ _ h]; rfl)
    have hex_i : ∃ i2 : ιX q, (bX q).repr ((τX_slice (l1, k) m) q) i2 ≠ 0 := by
      by_contra hall; push Not at hall
      apply hne
      have h0 : (bX q).repr ((τX_slice (l1, k) m) q) = 0 := Finsupp.ext hall
      exact (bX q).repr.injective (h0.trans (map_zero _).symm)
    obtain ⟨i2, hi2⟩ := hex_i
    rw [← hτX_slice_repr ⟨q, i2⟩ ⟨l1, hl1⟩ m k] at hi2
    have hdiv : (stride : ℤ) ∣ k := by by_contra h; exact hi2 (ite_eq_right h)
    rw [ite_eq_left hdiv] at hi2
    have hdeg_q : lat.1.2.2.2 l1 - 2 * (k / stride) + m.sum (fun α e => (e : ℤ) * (2 - sliceDeg α)) =
        2 - (q : ℤ) := by
      by_contra hne'
      exact hi2 (hhom.2.1 ⟨q, i2⟩ ⟨l1, hl1⟩ m (k / stride) hne')
    exact hodd_m_iff m q (hdeg_eq_to_par (.inl ⟨q, i2⟩) ⟨l1, hl1⟩ m (k / stride) hdeg_q)
  have hτZ_slice_par : ∀ t l m q, (τZ_slice t l m) q ≠ 0 →
      (Odd q ↔ Odd (m.sum fun i e => (e : ℤ) * deg i)) := by
    intro t ⟨l1, k⟩ m q hne
    have hl1 : l1 ∈ Wdeg := by by_contra h; exact hne (by rw [hτZ_slice_supp t _ _ h]; rfl)
    have hex_i : ∃ i2 : ιZ q, (bZ q).repr ((ordinaryCohomologyPullback ℂ
        (Point.continuousMap cn.2.1.inv) (τZ_slice t (l1, k) m)) q) i2 ≠ 0 := by
      by_contra hall; push Not at hall
      apply hne
      rw [← hinv_pb (τZ_slice t (l1, k) m)]
      have h0 : (bZ q).repr ((ordinaryCohomologyPullback ℂ
          (Point.continuousMap cn.2.1.inv) (τZ_slice t (l1, k) m)) q) = 0 := Finsupp.ext hall
      exact (bZ q).repr.injective (h0.trans (map_zero _).symm)
    obtain ⟨i2, hi2⟩ := hex_i
    have hrep : (if (stride : ℤ) ∣ k then (((maps.2.2 t ⟨q, i2⟩).coeff ⟨l1, hl1⟩).coeff m).coeff (k / stride) else 0) =
        (bZ q).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
          (τZ_slice t (l1, k) m)) q) i2 +
        (if (⟨l1, hl1⟩ : Wdeg) = 0 ∧ k = 0 ∧ m = 0 then
          (bZ q).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
            (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
              (masterCenterBranchShift X I r hr codimension t))) q) i2 else 0) -
        (if (⟨l1, hl1⟩ : Wdeg) = 0 ∧ k = -(stride : ℤ) ∧ m = 0 then
          (bZ q).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
            ((((r - 1 : ℕ) : ℂ) * lambdaPhase r t.val) • (1 : HZ))) q) i2 else 0) :=
      hτZ_slice_repr t ⟨q, i2⟩ ⟨l1, hl1⟩ m k
    by_cases h0 : (⟨l1, hl1⟩ : Wdeg) = 0 ∧ k = 0 ∧ m = 0
    · rcases h0 with ⟨hl0, rfl, rfl⟩
      have hl1_0 : l1 = 0 := congrArg Subtype.val hl0
      subst hl1_0
      have hdeg_q : q = 2 ∨ ((((maps.2.2 t ⟨q, i2⟩).coeff 0).coeff 0).coeff 0 ≠ 0) := by
        by_cases hm2 : (((maps.2.2 t ⟨q, i2⟩).coeff 0).coeff 0).coeff 0 ≠ 0
        · exact Or.inr hm2
        · push Not at hm2
          left
          have hdiv0 : (stride : ℤ) ∣ 0 := dvd_zero _
          have hne1 : ¬ ((⟨0, hl1⟩ : Wdeg) = 0 ∧ (0 : ℤ) = -(stride : ℤ) ∧ (0 : K →₀ ℕ) = 0) :=
            fun hc => by linarith [hc.2.1, hstride_pos]
          rw [if_pos (c := (stride : ℤ) ∣ 0) hdiv0,
            if_pos (c := (⟨0, hl1⟩ : Wdeg) = 0 ∧ (0 : ℤ) = 0 ∧ (0 : K →₀ ℕ) = 0) ⟨hl0, rfl, rfl⟩,
            if_neg (c := (⟨0, hl1⟩ : Wdeg) = 0 ∧ (0 : ℤ) = -(stride : ℤ) ∧ (0 : K →₀ ℕ) = 0) hne1,
            sub_zero, Int.zero_ediv, hl0, hm2] at hrep
          have hhj_ne : (bZ q).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
              (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
                (masterCenterBranchShift X I r hr codimension t))) q) i2 ≠ 0 := by
            intro h0'; rw [h0', add_zero] at hrep; exact hi2 hrep.symm
          rw [hinv_pb, hhom_pb] at hhj_ne
          let : SmoothOfRelativeDimension cn.2.2.1 (Z[X.over,I]).hom := cn.2.2.2.1
          let : T2Space (ComplexPoint Z[X.over,I]) := cn.2.2.2.2.2.2.2.2.1
          let : SecondCountableTopology (ComplexPoint Z[X.over,I]) := cn.2.2.2.2.2.2.2.2.2.1
          by_contra hq2
          apply hhj_ne
          rw [masterCenterBranchShift_def]
          have hof0 : (DirectSum.of (fun k => Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) k) 2
              (fourierInitialConstants X.over I cn.2.2.1 r t.val hr cn.2.2.2.2.1 cn.2.2.2.2.2.1).2.2) q = 0 :=
            DirectSum.of_eq_of_ne _ _ _ hq2
          rw [hof0]
          exact congrArg (fun f => f i2) (map_zero (bZ q).repr)
      rcases hdeg_q with rfl | hne_m
      · simp
      · have hdeg_eq : lat.1.2.2.2 0 - 2 * 0 + (0 : K →₀ ℕ).sum (fun α e => (e : ℤ) * (2 - sliceDeg α)) =
            2 - (q : ℤ) := by
          by_contra hne'
          exact hne_m (hhom.2.2 t ⟨q, i2⟩ 0 0 0 hne')
        exact hodd_m_iff 0 q (hdeg_eq_to_par (.inr ⟨q, t, i2⟩) 0 0 0 hdeg_eq)
    · by_cases h1 : (⟨l1, hl1⟩ : Wdeg) = 0 ∧ k = -(stride : ℤ) ∧ m = 0
      · rcases h1 with ⟨hl0, rfl, rfl⟩
        have hl1_0 : l1 = 0 := congrArg Subtype.val hl0
        subst hl1_0
        by_cases hm2 : (((maps.2.2 t ⟨q, i2⟩).coeff 0).coeff 0).coeff (-1) ≠ 0
        · have hdeg_eq : lat.1.2.2.2 0 - 2 * (-1) + (0 : K →₀ ℕ).sum (fun α e => (e : ℤ) * (2 - sliceDeg α)) =
              2 - (q : ℤ) := by
            by_contra hne'
            exact hm2 (hhom.2.2 t ⟨q, i2⟩ 0 0 (-1) hne')
          exact hodd_m_iff 0 q (hdeg_eq_to_par (.inr ⟨q, t, i2⟩) 0 0 (-1) hdeg_eq)
        · push Not at hm2
          have hdiv1 : (stride : ℤ) ∣ -(stride : ℤ) := dvd_neg.mpr (dvd_refl _)
          have hquot1 : (-(stride : ℤ)) / (stride : ℤ) = -1 := by
            rw [Int.neg_ediv_of_dvd (dvd_refl _), Int.ediv_self (ne_of_gt hstride_pos)]
          rw [if_pos (c := (stride : ℤ) ∣ -(stride : ℤ)) hdiv1,
            if_neg (c := (⟨0, hl1⟩ : Wdeg) = 0 ∧ -(stride : ℤ) = 0 ∧ (0 : K →₀ ℕ) = 0) h0,
            if_pos (c := (⟨0, hl1⟩ : Wdeg) = 0 ∧ -(stride : ℤ) = -(stride : ℤ) ∧ (0 : K →₀ ℕ) = 0) ⟨hl0, rfl, rfl⟩,
            add_zero, hl0, hquot1, hm2] at hrep
          have hph_ne : (bZ q).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
              ((((r - 1 : ℕ) : ℂ) * lambdaPhase r t.val) • (1 : HZ))) q) i2 ≠ 0 := by
            intro h0'; rw [h0', sub_zero] at hrep; exact hi2 hrep.symm
          rw [hinv_pb] at hph_ne
          have hq0 : q = 0 := by
            by_contra hq0
            apply hph_ne
            change (bZ q).repr ((((r - 1 : ℕ) : ℂ) * lambdaPhase r t.val) • ((1 : HZ) q)) i2 = 0
            have h1_0 : ((1 : HZ) q) = 0 := by
              change (DirectSum.of (fun k => Hℂ (TopCat.of (ComplexPoint cn.1.over)) k) 0 _ : HZ) q = 0
              exact DirectSum.of_eq_of_ne _ _ _ hq0
            rw [h1_0, smul_zero]
            exact congrArg (fun f => f i2) (map_zero (bZ q).repr)
          subst hq0; simp
      · rw [if_neg h0, if_neg h1, add_zero, sub_zero] at hrep
        rw [← hrep] at hi2
        have hdiv : (stride : ℤ) ∣ k := by by_contra h; exact hi2 (if_neg h)
        rw [if_pos hdiv] at hi2
        have hdeg_eq : lat.1.2.2.2 l1 - 2 * (k / stride) + m.sum (fun α e => (e : ℤ) * (2 - sliceDeg α)) =
            2 - (q : ℤ) := by
          by_contra hne'
          exact hi2 (hhom.2.2 t ⟨q, i2⟩ ⟨l1, hl1⟩ m (k / stride) hne')
        exact hodd_m_iff m q (hdeg_eq_to_par (.inr ⟨q, t, i2⟩) ⟨l1, hl1⟩ m (k / stride) hdeg_eq)
  -- Origin vanishing for `τX_slice` and `τZ_slice`
  have hV_zero : ∀ i, ((V i).coeff 0).coeff 0 = 0 :=
    fun i => ((isAdmissibleCoordinateInverse_iff p eW maps.1 V).mp hAdm0 i).1
  have hτX_slice_origin : ∀ k : ℤ, k ≤ 0 → τX_slice ((0 : N₁[X.over] × (Fin 3 → ℤ)), k) 0 = 0 := by
    intro k hk
    refine DirectSum.ext fun q => (bX q).repr.injective (Finsupp.ext fun i2 => ?_)
    change (bX q).repr ((τX_slice ((0 : Wdeg).val, k) 0) q) i2 = (bX q).repr ((0 : HX) q) i2
    rw [DirectSum.zero_apply, map_zero, Finsupp.zero_apply, ← hτX_slice_repr ⟨q, i2⟩ 0 0 k]
    have horig := novikovSuperSubstitution_origin hen.1 hV_zero (hNsub (.inl ⟨q, i2⟩))
    have hτX0 := congrArg (fun x : HX => BX_sig.repr x ⟨q, i2⟩) (hτX_origin k hk)
    rw [map_zero, Finsupp.zero_apply] at hτX0
    have hUW0_0 : (((UW (.inl ⟨q, i2⟩)).coeff 0).coeff 0).coeff k = 0 := by
      dsimp only [τX] at hτX0
      rw [map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single ⟨q, i2⟩] at hτX0
      · have hφ : φX ⟨q, i2⟩ = BX_sig ⟨q, i2⟩ := (hBX_sig_val ⟨q, i2⟩).symm
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, hφ,
          Module.Basis.repr_self, Finsupp.single_eq_same, mul_one] at hτX0
        dsimp only [point] at hτX0
        rw [dite_eq_left Wdeg.zero_mem] at hτX0
        exact hτX0
      · intro i' _ hi'
        have hφ : φX i' = BX_sig i' := (hBX_sig_val i').symm
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, hφ,
          Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hi'), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hUW (.inl ⟨q, i2⟩) 0 0 k] at hUW0_0
    by_cases hdiv : (stride : ℤ) ∣ k
    · rw [if_pos hdiv] at hUW0_0 ⊢
      exact (congrArg (fun x : LaurentSeries ℂ => x.coeff (k / stride)) horig).symm.trans hUW0_0
    · rw [if_neg hdiv]
  have hτZ_slice_origin : ∀ (t : Fin (r - 1)) (k : ℤ), k ≤ 0 →
      τZ_slice t ((0 : N₁[X.over] × (Fin 3 → ℤ)), k) 0 = 0 := by
    intro t k hk
    refine DirectSum.ext fun q => (bZ q).repr.injective (Finsupp.ext fun i2 => ?_)
    have hzero_rhs : (bZ q).repr ((0 : HZ) q) i2 = 0 := by
      change (bZ q).repr 0 i2 = 0
      exact congrArg (fun f => f i2) (map_zero (bZ q).repr)
    rw [hzero_rhs, ← hinv_pb (τZ_slice t (0, k) 0)]
    have hrep : (if (stride : ℤ) ∣ k then (((maps.2.2 t ⟨q, i2⟩).coeff 0).coeff 0).coeff (k / stride) else 0) =
        (bZ q).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
          (τZ_slice t (0, k) 0)) q) i2 +
        (if (0 : Wdeg) = 0 ∧ k = 0 ∧ (0 : K →₀ ℕ) = 0 then
          (bZ q).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
            (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
              (masterCenterBranchShift X I r hr codimension t))) q) i2 else 0) -
        (if (0 : Wdeg) = 0 ∧ k = -(stride : ℤ) ∧ (0 : K →₀ ℕ) = 0 then
          (bZ q).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
            ((((r - 1 : ℕ) : ℂ) * lambdaPhase r t.val) • (1 : HZ))) q) i2 else 0) :=
      hτZ_slice_repr t ⟨q, i2⟩ 0 0 k
    have horig := novikovSuperSubstitution_origin hen.1 hV_zero (hNsub (.inr ⟨q, t, i2⟩))
    have hτZ0 : BZ_sig.repr (τZ t (0, k) 0) ⟨q, i2⟩ = 0 := by
      rw [hτZ_origin t k hk]; exact congrArg (fun f => f ⟨q, i2⟩) (map_zero BZ_sig.repr)
    have hsumZ : BZ_sig.repr (∑ i' : IZ, point (.inr ⟨i'.1, t, i'.2⟩) (0, k) 0 • φZ i') ⟨q, i2⟩ =
        (((UW (.inr ⟨q, t, i2⟩)).coeff 0).coeff 0).coeff k := by
      rw [map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single ⟨q, i2⟩]
      · have hφ : φZ ⟨q, i2⟩ = BZ_sig ⟨q, i2⟩ := by
          dsimp only [φZ]; rw [hhom_pb]; exact (hBZ_sig_val ⟨q, i2⟩).symm
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, hφ,
          Module.Basis.repr_self, Finsupp.single_eq_same, mul_one]
        dsimp only [point]
        rw [dite_eq_left Wdeg.zero_mem]
        rfl
      · intro i' _ hi'
        have hφ : φZ i' = BZ_sig i' := by
          dsimp only [φZ]; rw [hhom_pb]; exact (hBZ_sig_val i').symm
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, hφ,
          Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hi'), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    dsimp only [τZ] at hτZ0
    rw [map_sub, map_add, Finsupp.sub_apply, Finsupp.add_apply, hsumZ, hUW (.inr ⟨q, t, i2⟩) 0 0 k] at hτZ0
    have hlhs : (if (stride : ℤ) ∣ k then (((maps.2.2 t ⟨q, i2⟩).coeff 0).coeff 0).coeff (k / stride) else 0) =
        (if (stride : ℤ) ∣ k then (((U (.inr ⟨q, t, i2⟩)).coeff 0).coeff 0).coeff (k / stride) else 0) := by
      by_cases hdiv : (stride : ℤ) ∣ k
      · rw [if_pos hdiv, if_pos hdiv]
        exact (congrArg (fun x : LaurentSeries ℂ => x.coeff (k / stride)) horig).symm
      · rw [if_neg hdiv, if_neg hdiv]
    rw [hlhs] at hrep
    have hshift_eq : BZ_sig.repr (if (((0 : N₁[X.over] × (Fin 3 → ℤ)), k) : L) = 0 ∧ (0 : K →₀ ℕ) = 0 then
          ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
            (masterCenterBranchShift X I r hr codimension t) else 0) ⟨q, i2⟩ =
        if (0 : Wdeg) = 0 ∧ k = 0 ∧ (0 : K →₀ ℕ) = 0 then
          (bZ q).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
            (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
              (masterCenterBranchShift X I r hr codimension t))) q) i2 else 0 := by
      by_cases hk0 : k = 0
      · subst hk0
        rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl, rfl⟩, hinv_pb]
        exact hBZ_sig_repr _ ⟨q, i2⟩
      · rw [if_neg (fun hc => hk0 (congrArg Prod.snd hc.1)),
          if_neg (fun hc => hk0 hc.2.1), map_zero, Finsupp.zero_apply]
    have hphase_eq : BZ_sig.repr (if (((0 : N₁[X.over] × (Fin 3 → ℤ)), k) : L) = (0, -(stride : ℤ)) ∧ (0 : K →₀ ℕ) = 0 then
          (((r - 1 : ℕ) : ℂ) * lambdaPhase r t.val) • (1 : HZ) else 0) ⟨q, i2⟩ =
        if (0 : Wdeg) = 0 ∧ k = -(stride : ℤ) ∧ (0 : K →₀ ℕ) = 0 then
          (bZ q).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
            ((((r - 1 : ℕ) : ℂ) * lambdaPhase r t.val) • (1 : HZ))) q) i2 else 0 := by
      by_cases hk1 : k = -(stride : ℤ)
      · subst hk1
        rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl, rfl⟩, hinv_pb]
        exact hBZ_sig_repr _ ⟨q, i2⟩
      · rw [if_neg (fun hc => hk1 (congrArg Prod.snd hc.1)),
          if_neg (fun hc => hk1 hc.2.1), map_zero, Finsupp.zero_apply]
    rw [hshift_eq, hphase_eq] at hτZ0
    rw [hrep, sub_add_cancel, add_sub_cancel_right] at hτZ0
    exact hτZ0
  exact ⟨hτX_slice_supp, hτX_supp, hτZ_slice_supp, hτZ_supp, hτX_slice_par, hτZ_slice_par,
    hτX_slice_origin, hτZ_slice_origin⟩

end HodgeAtoms
