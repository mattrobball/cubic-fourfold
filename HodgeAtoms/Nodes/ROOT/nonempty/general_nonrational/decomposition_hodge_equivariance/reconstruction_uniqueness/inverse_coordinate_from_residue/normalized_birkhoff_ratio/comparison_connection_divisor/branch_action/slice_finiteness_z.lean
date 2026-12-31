module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.«def».iritani.coordinate_inverse
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_connection_data
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_master_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
public import TauCeti.RingTheory.HahnSeries.Map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_finiteness_origin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_finiteness_fin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_pole_cone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_bounds
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.positive_energy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.exponent_fibers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.laurent_lower_bound
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.finite_bulk_derivative_terms
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.slice_bulk_center_ramified_repr
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.degrees
import HodgeAtoms.Nodes.«def».iritani.admissible_coordinate_inverse.api
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.origin
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.center_zero
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.center_bound.api
import HodgeAtoms.Nodes.«def».iritani.master_center_branch_transform.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.ordinary_cohomology_pullback_of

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
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open TauCeti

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

/-- Helper for `divisorBranch_slice_finiteness_Z`: slice parity and origin vanishing. -/
theorem divisorBranch_slice_finiteness_Z_par_origin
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
    let ex := masterFourierNovikovExponents X I r hr codimension g
    let S₀W := 𝒮(p,eW,LaurentSeries ℂ)
    let RW := 𝒮(p,eW,LaurentSeries (LaurentPolynomial ℂ))
    let coefW (a : RW) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
    let sgn (m : K →₀ ℕ) (i : ℕ) : ℂ := (-1) ^ (TauCeti.oddDegree p m * i)
    let L := (N₁[X.over] × (Fin 3 → ℤ)) × ℤ
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let HZ := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
    let φX (i : IX) : HX := DirectSum.of _ i.1 (bX i.1 i.2)
    let φZ (i : IZ) : HZ := ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
      (DirectSum.of _ i.1 (bZ i.1 i.2))
    (∀ i, bXt i = finiteSliceKirwanClasses X I r hr codimension g h bX bZ uX uZ i) →
    ∀ A B C, ∀ (Aθ Φθ ΨW : Matrix K K RW) (Tθ Vθ : K → S₀W),
    IritaniFiniteSliceComparisonColumns X I r hr codimension g ampleW h bX bZ hUnitX hUnitZ frame P A B C →
    (∀ i d m k, (((Tθ i).coeff d).coeff m).coeff k =
      if (stride : ℤ) ∣ k then (((maps.1 i).coeff d).coeff m).coeff (k / stride) else 0) →
    IsAdmissibleCoordinateInverse p eW Tθ Vθ →
    (∀ i j d m k z, coefW (Aθ i j) d m k z =
      if 0 ≤ z then sgn m (Sum.elim (fun a => a.1) (fun a => a.1) i) *
        bXt.repr ((A j d m k).coeff z.toNat) i else 0) →
    (∀ (i : IX) j d m k z, coefW (Φθ (.inl i) j) d m k z =
      if 0 ≤ z then sgn m i.1 *
        (bX i.1).repr (((B j d m k).coeff z.toNat) i.1) i.2 else 0) →
    (∀ (l : Fin (r - 1)) (i : IZ) j d m k z, coefW (Φθ (.inr ⟨i.1,l,i.2⟩) j) d m k z =
      if 0 ≤ z then sgn m i.1 *
        (bZ i.1).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
          ((C l j d m k).coeff z.toNat)) i.1) i.2 else 0) →
    IsUnit Aθ →
    (∀ i j, IsLoopBulkSubstitution p eW Vθ ((Φθ * Ring.inverse Aθ) i j) (ΨW i j)) →
    ∀ V U UW : K → S₀W, IsAdmissibleCoordinateInverse p eW maps.1 V →
    (∀ i, NovikovSuperSubstitution p eW V (target i) (U i)) →
    (∀ i d m k, (((UW i).coeff d).coeff m).coeff k =
      if (stride : ℤ) ∣ k then (((U i).coeff d).coeff m).coeff (k / stride) else 0) →
    let point (i : K) (l : L) (m : K →₀ ℕ) : ℂ :=
      if hl : l.1 ∈ Wdeg then (((UW i).coeff ⟨l.1, hl⟩).coeff m).coeff l.2 else 0
    let τZ (j : Fin (r - 1)) (l : L) (m : K →₀ ℕ) : HZ :=
      ∑ i : IZ, point (.inr ⟨i.1, j, i.2⟩) l m • φZ i +
        (if l = (0, -(stride : ℤ)) ∧ m = 0 then (((r - 1 : ℕ) : ℂ) * lambdaPhase r j.val) • 1 else 0) -
        (if l = 0 ∧ m = 0 then ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
          (masterCenterBranchShift X I r hr codimension j) else 0)
    let entry (i j : K) (q : ℕ) (l : L) (m : K →₀ ℕ) (n : ℕ) : ℂ :=
      if hl : l.1 ∈ Wdeg then sgn m q * coefW (ΨW i j) ⟨l.1, hl⟩ m l.2 n else 0
    ∀ (vX : K → L → (K →₀ ℕ) → Polynomial HX) (vZ : Fin (r - 1) → K → L → (K →₀ ℕ) → Polynomial HZ),
    (∀ j l m n, (vX j l m).coeff n = ∑ i : IX, entry (.inl i) j i.1 l m n • φX i) →
    (∀ t j l m n, (vZ t j l m).coeff n = ∑ i : IZ, entry (.inr ⟨i.1, t, i.2⟩) j i.1 l m n • φZ i) →
    let exZ (d : effectiveNumericalCurveClasses cn.1.structureMap) : L :=
      (((ex.2.2 d).1.1, 0), (stride : ℤ) * (ex.2.2 d).2)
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
    let vZ₀ (t : Fin (r - 1)) (j : K) (l : L) (m : K →₀ ℕ) : Polynomial HZ :=
      if hl : l.1 ∈ Wdeg then C t j ⟨l.1, hl⟩ m l.2 else 0
    (∀ t l m q, (τZ_slice t l m) q ≠ 0 → (Odd q ↔ Odd (m.sum fun i e => (e : ℤ) * deg i))) ∧
    (∀ t k, k ≤ 0 → τZ_slice t (0, k) 0 = 0) := by
  intro K IX IZ p deg uX uZ cn maps target Wdeg eW stride ex S₀W RW coefW sgn L HX HZ φX φZ
    hXt A B C Aθ Φθ ΨW Tθ Vθ hcols hTθ hAdmθ hAθ hΦinl hΦinr hIsUnit hSubLoop
    V0 U0 UW0 hAdm0 hNsub hUW point τZ entry vX vZ hvX hvZ exZ τZ_slice vZ₀
  classical
  have hstride_pos_nat : 0 < stride := by by_cases he : Even r <;> simp [stride, he]
  have hstride_pos : (0 : ℤ) < (stride : ℤ) := by exact_mod_cast hstride_pos_nat
  have he_pos := masterEffectiveEnergy_pos_and_finite X.over I r hr codimension
    ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g ampleW
  have hinv_pb : ∀ x : HZ, ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv) x = x :=
    comparison_center_inv_pullback X I r hr codimension
  have hhom_pb : ∀ x : OrdinaryCohomologyRing (ComplexPoint Z[X.over,I]) ℂ,
      ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom) x = x :=
    masterCenterNormalData_pullback_apply X I r hr codimension
  have horig_all := comparison_finiteness_origin X I r hr codimension g ampleX ampleW h bX bZ
    hUnitX hUnitZ frame P one hOne hP bXt hXt A B C Aθ Φθ ΨW Tθ Vθ hcols hTθ hAdmθ hAθ
    hΦinl hΦinr hIsUnit hSubLoop V0 U0 UW0 hAdm0 hNsub hUW vX vZ hvX hvZ
  obtain ⟨hU0_hom, hτX_origin, hτZ_origin, -, -, hτZ_par⟩ := horig_all
  have hfin_target_all := comparison_finiteness_fin X I r hr codimension g ampleX ampleW h bX bZ
    hUnitX hUnitZ frame P one hOne hP bXt hXt A B C Aθ Φθ ΨW Tθ Vθ hcols hTθ hAdmθ hAθ
    hΦinl hΦinr hIsUnit hSubLoop V0 U0 UW0 hAdm0 hNsub hUW vX vZ hvX hvZ
    hU0_hom hτX_origin hτZ_origin
  obtain ⟨-, -, hfin_Z_target_base⟩ := hfin_target_all
  have hτZ_slice_repr := slice_bulk_center_ramified_repr X I r hr codimension g ampleW h
    bX bZ hUnitX hUnitZ frame P one hOne hP bXt
  obtain ⟨ρ, hρnn, hρpos, hρfin⟩ := slice_bulk_positive_energy X I r hr codimension g ampleW K
  obtain ⟨-, hexZ_mem, -, -, hexZ_fib, -⟩ := slice_bulk_exponent_fibers X I r hr codimension g
  have hexZ_fst : ∀ dd, (exZ dd).1 = (ex.2.2 dd).1 := fun dd =>
    Prod.ext rfl (by
      have h1 := congrArg Prod.snd (masterFourierNovikovExponents_center_fst_apply X I r hr codimension g dd)
      simpa using h1.symm)
  have hτZ_slice_supp : ∀ t l m, l.1 ∉ Wdeg → τZ_slice t l m = 0 := fun t l m hl => by
    dsimp only [τZ_slice]; rw [ite_eq_right (fun hc => hl hc.1)]
  have hτZ_supp : ∀ t l m, l.1 ∉ Wdeg → τZ t l m = 0 := fun t l m hl => by
    dsimp only [τZ]
    have h1 : (∑ i : IZ, point (.inr ⟨i.1, t, i.2⟩) l m • φZ i) = 0 :=
      Finset.sum_eq_zero fun i _ => by dsimp only [point]; rw [dite_eq_right hl, zero_smul]
    have h2 : ¬ (l = (0, -(stride : ℤ)) ∧ m = 0) := fun hc => hl (by rw [hc.1]; exact Wdeg.zero_mem)
    have h3 : ¬ (l = 0 ∧ m = 0) := fun hc => hl (by rw [hc.1]; exact Wdeg.zero_mem)
    rw [h1, ite_eq_right h2, ite_eq_right h3]; simp
  let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
  let sliceDeg : K → ℤ := Sum.elim
    (fun i : IX => (i.1 : ℤ))
    (fun i : Σ q, Fin (r - 1) × ιZ q => (i.1 : ℤ) + 2 * (i.2.1.val : ℤ) + 2)
  have hhom := finiteSliceNormalizedSeries_homogeneous X I r hr codimension g h bX bZ uX uZ N
    frame.basis one frame.degree hOne frame.homogeneous P hP bXt hXt ampleW
  have h2Z : (2 : ZMod 2) = 0 := by decide
  have hdeg_mod2 : ∀ α : K, (deg α : ZMod 2) = p α := fun α => by cases α <;> simp [deg, p]
  have hsliceDeg_mod2 : ∀ α : K, (sliceDeg α : ZMod 2) = p α := fun α => by
    cases α with
    | inl a => simp [sliceDeg, p]
    | inr a => simp [sliceDeg, p, h2Z]
  have hlat_even : ∀ d : Wdeg, (lat.1.2.2.2 d.val : ZMod 2) = 0 := fun d => by
    have h : Even (lat.1.2.2.2 d.val) :=
      equivariantCurveLattice_degree_even (R := ℂ) (X := X.over) I r hr codimension _ g d.val
    rcases h with ⟨k, hk⟩
    change ((lat.1.2.2.2 d.val : ℤ) : ZMod 2) = 0
    rw [hk, ← two_mul]; push_cast; simp [h2Z]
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
      · exfalso; rw [ht, ← two_mul] at h1; push_cast at h1; simp [h2Z] at h1
      · exact ho
    · intro ⟨t, ht⟩; rw [ht]; push_cast; simp [h2Z]
  have hdeg_eq_to_par : ∀ (i : K) (d : Wdeg) (m : K →₀ ℕ) (j : ℤ),
      lat.1.2.2.2 d.val - 2 * j + m.sum (fun α e => (e : ℤ) * (2 - sliceDeg α)) = 2 - deg i →
      (TauCeti.oddDegree p m : ZMod 2) = p i := by
    intro i d m j heq
    have hcast := congrArg (Int.cast (R := ZMod 2)) heq
    have hsum_cast : ((m.sum (fun α e => (e : ℤ) * (2 - sliceDeg α)) : ℤ) : ZMod 2) =
        (TauCeti.oddDegree p m : ZMod 2) := by
      rw [Finsupp.sum, TauCeti.oddDegree_apply, Finsupp.sum]; push_cast
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [h2Z, zero_sub, hsliceDeg_mod2]
      have hneg : ∀ x : ZMod 2, -x = x := by decide
      rw [hneg]
      by_cases hpa : p α = 1
      · rw [ite_eq_left hpa, hpa, mul_one]
      · have hpa0 : p α = 0 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (p α) |>.resolve_right hpa
        rw [ite_eq_right hpa, hpa0, mul_zero]
    rw [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_sub, Int.cast_ofNat,
      hlat_even d, h2Z, hsum_cast, hdeg_mod2] at hcast
    have hneg : ∀ x : ZMod 2, -x = x := by decide
    simpa [hneg] using hcast
  have : IsIntegral X.over.left := X.isIntegral
  have : Smooth X.over.hom := X.smooth
  have : SmoothOfRelativeDimension cn.2.2.1 (Z[X.over,I]).hom := cn.2.2.2.1
  have : T2Space (ComplexPoint Z[X.over,I]) := cn.2.2.2.2.2.2.2.2.1
  have : SecondCountableTopology (ComplexPoint Z[X.over,I]) := cn.2.2.2.2.2.2.2.2.2.1
  have hτZ_slice_par : ∀ t l m q, (τZ_slice t l m) q ≠ 0 →
      (Odd q ↔ Odd (m.sum fun i e => (e : ℤ) * deg i)) := by
    intro t ⟨l1, k⟩ m q hne
    have hl1 : l1 ∈ Wdeg := by by_contra h; exact hne (by rw [hτZ_slice_supp t _ _ h]; rfl)
    have hex_i : ∃ i2 : ιZ q, (bZ q).repr ((ordinaryCohomologyPullback ℂ
        (Point.continuousMap cn.2.1.inv) (τZ_slice t (l1, k) m)) q) i2 ≠ 0 := by
      by_contra hall; push Not at hall
      apply hne
      rw [← hinv_pb (τZ_slice t (l1, k) m)]
      exact (bZ q).repr.injective ((Finsupp.ext hall).trans (map_zero _).symm)
    obtain ⟨i2, hi2⟩ := hex_i
    have hrep : (if (stride : ℤ) ∣ k then (((maps.2.2 t ⟨q, i2⟩).coeff ⟨l1, hl1⟩).coeff m).coeff (k / stride) else 0) =
        (bZ q).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv) (τZ_slice t (l1, k) m)) q) i2 +
        (if (⟨l1, hl1⟩ : Wdeg) = 0 ∧ k = 0 ∧ m = 0 then
          (bZ q).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
            (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
              (masterCenterBranchShift X I r hr codimension t))) q) i2 else 0) -
        (if (⟨l1, hl1⟩ : Wdeg) = 0 ∧ k = -(stride : ℤ) ∧ m = 0 then
          (bZ q).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
            ((((r - 1 : ℕ) : ℂ) * lambdaPhase r t.val) • (1 : HZ))) q) i2 else 0) :=
      hτZ_slice_repr t ⟨q, i2⟩ ⟨l1, hl1⟩ m k
    by_cases h0 : (⟨l1, hl1⟩ : Wdeg) = 0 ∧ k = 0 ∧ m = 0
    · rw [h0.2.2]
      by_cases hm2 : (((maps.2.2 t ⟨q, i2⟩).coeff 0).coeff 0).coeff 0 ≠ 0
      · have hdeg_eq : lat.1.2.2.2 0 - 2 * 0 + (0 : K →₀ ℕ).sum (fun α e => (e : ℤ) * (2 - sliceDeg α)) =
            2 - (q : ℤ) := by
          by_contra hne'
          exact hm2 (hhom.2.2 t ⟨q, i2⟩ 0 0 0 hne')
        exact hodd_m_iff 0 q (hdeg_eq_to_par (.inr ⟨q, t, i2⟩) 0 0 0 hdeg_eq)
      · push Not at hm2
        rw [h0.2.1, h0.2.2] at hi2
        rw [h0.1, h0.2.1, h0.2.2,
          show (if (stride : ℤ) ∣ (0 : ℤ) then (((maps.2.2 t ⟨q, i2⟩).coeff 0).coeff 0).coeff ((0 : ℤ) / stride) else 0) = 0 by
            rw [ite_eq_left (dvd_zero _), Int.zero_ediv, hm2],
          show (if (0 : Wdeg) = 0 ∧ (0 : ℤ) = 0 ∧ (0 : K →₀ ℕ) = 0 then
              (bZ q).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
                (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
                  (masterCenterBranchShift X I r hr codimension t))) q) i2 else 0) =
              (bZ q).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
                (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
                  (masterCenterBranchShift X I r hr codimension t))) q) i2 from ite_eq_left ⟨rfl, rfl, rfl⟩,
          show (if (0 : Wdeg) = 0 ∧ (0 : ℤ) = -(stride : ℤ) ∧ (0 : K →₀ ℕ) = 0 then
              (bZ q).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
                ((((r - 1 : ℕ) : ℂ) * lambdaPhase r t.val) • (1 : HZ))) q) i2 else 0) = 0 from
              ite_eq_right (fun hc => by have := hc.2.1; linarith),
          sub_zero] at hrep
        have hhj_ne : (bZ q).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
            (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
              (masterCenterBranchShift X I r hr codimension t))) q) i2 ≠ 0 := by
          intro h0'; rw [h0', add_zero] at hrep; exact hi2 hrep.symm
        have hX : ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
            (masterCenterBranchShift X I r hr codimension t) =
            DirectSum.of (fun n : ℕ => Hℂ (TopCat.of (ComplexPoint cn.1.over)) n) 2
              ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
                (M := ModuleCat.of ℂ ℂ)
                (TopCat.ofHom (Point.continuousMap cn.2.1.hom)) 2).hom
                (fourierInitialConstants X.over I cn.2.2.1 r t.val hr
                  cn.2.2.2.2.1 cn.2.2.2.2.2.1).2.2) := by
          rw [masterCenterBranchShift_def]
          exact masterBorelSupportGysin_ordinaryCohomologyPullback_of
            (Point.continuousMap cn.2.1.hom) 2 _
        rw [hX] at hhj_ne
        rw [masterBorelSupportGysin_ordinaryCohomologyPullback_of
          (Point.continuousMap cn.2.1.inv) 2 _] at hhj_ne
        have hq2 : q = 2 := by
          by_contra hq2
          apply hhj_ne
          rw [DirectSum.of_eq_of_ne (2 : ℕ) q _ hq2, map_zero, Finsupp.zero_apply]
        subst hq2; simp
    · by_cases h1 : (⟨l1, hl1⟩ : Wdeg) = 0 ∧ k = -(stride : ℤ) ∧ m = 0
      · rw [h1.2.2]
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
          rw [h1.2.1, h1.2.2] at hi2
          rw [h1.1, h1.2.1, h1.2.2,
            show (if (stride : ℤ) ∣ -(stride : ℤ) then (((maps.2.2 t ⟨q, i2⟩).coeff 0).coeff 0).coeff ((-(stride : ℤ)) / stride) else 0) = 0 by
              rw [ite_eq_left hdiv1, hquot1, hm2],
            show (if (0 : Wdeg) = 0 ∧ -(stride : ℤ) = 0 ∧ (0 : K →₀ ℕ) = 0 then
                (bZ q).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
                  (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
                    (masterCenterBranchShift X I r hr codimension t))) q) i2 else 0) = 0 from
                ite_eq_right (fun hc => by have := hc.2.1; linarith),
            show (if (0 : Wdeg) = 0 ∧ -(stride : ℤ) = -(stride : ℤ) ∧ (0 : K →₀ ℕ) = 0 then
                (bZ q).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
                  ((((r - 1 : ℕ) : ℂ) * lambdaPhase r t.val) • (1 : HZ))) q) i2 else 0) =
                (bZ q).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
                  ((((r - 1 : ℕ) : ℂ) * lambdaPhase r t.val) • (1 : HZ))) q) i2 from ite_eq_left ⟨rfl, rfl, rfl⟩,
            add_zero] at hrep
          have hph_ne : (bZ q).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
              ((((r - 1 : ℕ) : ℂ) * lambdaPhase r t.val) • (1 : HZ))) q) i2 ≠ 0 := by
            intro h0'; rw [h0', sub_zero] at hrep; exact hi2 hrep.symm
          rw [hinv_pb] at hph_ne
          have hq0 : q = 0 := by
            by_contra hq0
            apply hph_ne
            have h1_0 : ((1 : HZ) q) = 0 := by
              rw [masterBorelSupportGysin_one_ordinaryCohomologyRing (ComplexPoint cn.1.over)]
              exact DirectSum.of_eq_of_ne (0 : ℕ) q _ hq0
            change (bZ q).repr ((((r - 1 : ℕ) : ℂ) * lambdaPhase r t.val) • ((1 : HZ) q)) i2 = 0
            have hz : (bZ q).repr (0 : Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q) i2 = 0 := by
              rw [map_zero, Finsupp.zero_apply]
            rw [h1_0, smul_zero]
            exact hz
          subst hq0; simp
      · rw [ite_eq_right h0, ite_eq_right h1, add_zero, sub_zero] at hrep
        rw [← hrep] at hi2
        have hdiv : (stride : ℤ) ∣ k := by by_contra h; exact hi2 (ite_eq_right h)
        rw [ite_eq_left hdiv] at hi2
        have hdeg_eq : lat.1.2.2.2 l1 - 2 * (k / stride) + m.sum (fun α e => (e : ℤ) * (2 - sliceDeg α)) =
            2 - (q : ℤ) := by
          by_contra hne'
          exact hi2 (hhom.2.2 t ⟨q, i2⟩ ⟨l1, hl1⟩ m (k / stride) hne')
        exact hodd_m_iff m q (hdeg_eq_to_par (.inr ⟨q, t, i2⟩) ⟨l1, hl1⟩ m (k / stride) hdeg_eq)
  have hV0_zero : ∀ i, ((V0 i).coeff 0).coeff 0 = 0 :=
    fun i => ((isAdmissibleCoordinateInverse_iff p eW maps.1 V0).mp hAdm0 i).1
  have hτZ_slice_origin : ∀ (t : Fin (r - 1)) (k : ℤ), k ≤ 0 → τZ_slice t (0, k) 0 = 0 := by
    intro t k hk
    refine DirectSum.ext fun q => (bZ q).repr.injective (Finsupp.ext fun i2 => ?_)
    have h0 : (bZ q).repr ((0 : HZ) q) i2 = 0 := by
      change (bZ q).repr 0 i2 = 0; rw [map_zero, Finsupp.zero_apply]
    rw [h0, ← hinv_pb (τZ_slice t (0, k) 0)]
    dsimp only [τZ_slice]
    have hrep := hτZ_slice_repr t ⟨q, i2⟩ 0 0 k
    dsimp only at hrep
    have horig := novikovSuperSubstitution_origin he_pos.1 hV0_zero (hNsub (.inr ⟨q, t, i2⟩))
    have hUW_eq : (if (stride : ℤ) ∣ k then (((maps.2.2 t ⟨q, i2⟩).coeff 0).coeff 0).coeff (k / stride) else 0) =
        (((UW0 (.inr ⟨q, t, i2⟩)).coeff 0).coeff 0).coeff k := by
      rw [hUW (.inr ⟨q, t, i2⟩) 0 0 k]
      by_cases hdiv : (stride : ℤ) ∣ k
      · rw [ite_eq_left hdiv, ite_eq_left hdiv]
        exact (congrArg (fun x : LaurentSeries ℂ => x.coeff (k / stride)) horig).symm
      · rw [ite_eq_right hdiv, ite_eq_right hdiv]
    let c : HZ →ₗ[ℂ] ℂ := ((bZ q).coord i2).comp
      (DirectSum.component ℂ ℕ (fun n => Hℂ (TopCat.of (ComplexPoint cn.1.over)) n) q)
    have hc_apply : ∀ x : HZ, c x = (bZ q).repr (x q) i2 := fun x => rfl
    have hτZ0 : c (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
        (τZ t (0, k) 0)) = 0 := by
      have h0c := congrArg (fun x : HZ => c (ordinaryCohomologyPullback ℂ
        (Point.continuousMap cn.2.1.inv) x)) (hτZ_origin t k hk)
      have hp0 : ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv) (0 : HZ) = 0 := by
        exact map_zero _
      have hR : c (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv) (0 : HZ)) = 0 := by
        rw [hp0]
        exact map_zero c
      exact h0c.trans hR
    rw [hinv_pb] at hτZ0
    dsimp only [τZ] at hτZ0
    rw [map_sub, map_add, map_sum] at hτZ0
    simp only [hc_apply] at hτZ0
    have hsum_i : (∑ j : IZ, (bZ q).repr ((point (.inr ⟨j.1, t, j.2⟩) (0, k) 0 • φZ j) q) i2) =
        (((UW0 (.inr ⟨q, t, i2⟩)).coeff 0).coeff 0).coeff k := by
      rw [Finset.sum_eq_single (⟨q, i2⟩ : IZ)]
      · change c (point (.inr ⟨q, t, i2⟩) (0, k) 0 • φZ ⟨q, i2⟩) =
          (((UW0 (.inr ⟨q, t, i2⟩)).coeff 0).coeff 0).coeff k
        dsimp only [φZ, point]
        rw [dite_eq_left Wdeg.zero_mem, map_smul, hhom_pb]
        have hcX : c (DirectSum.of (fun n : ℕ =>
            Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) n) q ((bZ q) i2)) = 1 := by
          change (bZ q).repr ((DirectSum.of (fun n : ℕ =>
            Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) n) q ((bZ q) i2)) q) i2 = 1
          rw [DirectSum.of_eq_same, Module.Basis.repr_self, Finsupp.single_eq_same]
        rw [hcX, smul_eq_mul, mul_one, show (⟨0, Wdeg.zero_mem⟩ : Wdeg) = 0 from Subtype.ext rfl]
      · intro j _ hj
        change c (point (.inr ⟨j.1, t, j.2⟩) (0, k) 0 • φZ j) = 0
        dsimp only [φZ, point]
        rw [dite_eq_left Wdeg.zero_mem, map_smul, hhom_pb]
        have hcXj : c (DirectSum.of (fun n : ℕ =>
            Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) n) j.1 ((bZ j.1) j.2)) = 0 := by
          change (bZ q).repr ((DirectSum.of (fun n : ℕ =>
            Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) n) j.1 ((bZ j.1) j.2)) q) i2 = 0
          by_cases hq' : j.1 = q
          · rcases j with ⟨q', j2⟩; dsimp only at hq'; subst hq'
            have hj2 : j2 ≠ i2 := fun hc => hj (by rw [hc])
            rw [DirectSum.of_eq_same, Module.Basis.repr_self, Finsupp.single_eq_of_ne hj2.symm]
          · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hq'), map_zero, Finsupp.zero_apply]
        rw [hcXj, smul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    dsimp only [point, φZ] at hsum_i
    rw [hsum_i, ← hUW_eq, hrep] at hτZ0
    simp only [Prod.mk.injEq, eq_self_iff_true, true_and, and_true, stride] at hτZ0
    have hph_if : (bZ q).repr ((if ((((0 : N₁[X.over] × (Fin 3 → ℤ)), k) : L) =
          (((0 : N₁[X.over] × (Fin 3 → ℤ)), -(((if Even r then 1 else 2 : ℕ) : ℤ))) : L)) then
        (((r - 1 : ℕ) : ℂ) * lambdaPhase r t.val) • (1 : HZ) else 0) q) i2 =
        if k = -(((if Even r then 1 else 2 : ℕ) : ℤ)) then
          (bZ q).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
            ((((r - 1 : ℕ) : ℂ) * lambdaPhase r t.val) • (1 : HZ))) q) i2 else 0 := by
      by_cases hk : k = -(((if Even r then 1 else 2 : ℕ) : ℤ))
      · have hc : (((0 : N₁[X.over] × (Fin 3 → ℤ)), k) : L) =
            (((0 : N₁[X.over] × (Fin 3 → ℤ)), -(((if Even r then 1 else 2 : ℕ) : ℤ))) : L) := by
          rw [hk]
        rw [ite_eq_left hc, ite_eq_left hk, hinv_pb]
        rfl
      · have hc : ¬ (((0 : N₁[X.over] × (Fin 3 → ℤ)), k) : L) =
            (((0 : N₁[X.over] × (Fin 3 → ℤ)), -(((if Even r then 1 else 2 : ℕ) : ℤ))) : L) :=
          fun h => hk (congrArg Prod.snd h)
        rw [ite_eq_right hc, ite_eq_right hk]
        change (bZ q).repr (0 : Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q) i2 = 0
        rw [map_zero, Finsupp.zero_apply]
    have hhj_if : (bZ q).repr ((if ((0 : N₁[X.over] × (Fin 3 → ℤ)), k) = (0 : L) then
        ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
          (masterCenterBranchShift X I r hr codimension t) else 0) q) i2 =
        if k = 0 then
          (bZ q).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
            (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
              (masterCenterBranchShift X I r hr codimension t))) q) i2 else 0 := by
      by_cases hk : k = 0
      · have hc : ((0 : N₁[X.over] × (Fin 3 → ℤ)), k) = (0 : L) := by
          rw [hk]; rfl
        rw [ite_eq_left hc, ite_eq_left hk, hinv_pb]
        rfl
      · have hc : ¬ ((0 : N₁[X.over] × (Fin 3 → ℤ)), k) = (0 : L) := by
          intro h; apply hk; simpa using congrArg Prod.snd h
        rw [ite_eq_right hc, ite_eq_right hk]
        change (bZ q).repr (0 : Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q) i2 = 0
        rw [map_zero, Finsupp.zero_apply]
    rw [hph_if, hhj_if] at hτZ0
    have hclean : (bZ q).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
        (τZ_slice t (0, k) 0)) q) i2 = 0 := by
      dsimp only
      linear_combination hτZ0
    exact hclean
  exact ⟨hτZ_slice_par, hτZ_slice_origin⟩

/-- Support, parity, finiteness, and Laurent lower bounds for the center branches `Z t` in the
divisor comparison branch action. -/
@[blueprint "HodgeAtoms.divisorBranch_slice_finiteness_Z"]
theorem divisorBranch_slice_finiteness_Z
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
    let ex := masterFourierNovikovExponents X I r hr codimension g
    let S₀W := 𝒮(p,eW,LaurentSeries ℂ)
    let RW := 𝒮(p,eW,LaurentSeries (LaurentPolynomial ℂ))
    let coefW (a : RW) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
    let sgn (m : K →₀ ℕ) (i : ℕ) : ℂ := (-1) ^ (TauCeti.oddDegree p m * i)
    let L := (N₁[X.over] × (Fin 3 → ℤ)) × ℤ
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let HZ := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
    let φX (i : IX) : HX := DirectSum.of _ i.1 (bX i.1 i.2)
    let φZ (i : IZ) : HZ := ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
      (DirectSum.of _ i.1 (bZ i.1 i.2))
    (∀ i, bXt i = finiteSliceKirwanClasses X I r hr codimension g h bX bZ uX uZ i) →
    ∀ A B C, ∀ (Aθ Φθ ΨW : Matrix K K RW) (Tθ Vθ : K → S₀W),
    IritaniFiniteSliceComparisonColumns X I r hr codimension g ampleW h bX bZ hUnitX hUnitZ frame P A B C →
    (∀ i d m k, (((Tθ i).coeff d).coeff m).coeff k =
      if (stride : ℤ) ∣ k then (((maps.1 i).coeff d).coeff m).coeff (k / stride) else 0) →
    IsAdmissibleCoordinateInverse p eW Tθ Vθ →
    (∀ i j d m k z, coefW (Aθ i j) d m k z =
      if 0 ≤ z then sgn m (Sum.elim (fun a => a.1) (fun a => a.1) i) *
        bXt.repr ((A j d m k).coeff z.toNat) i else 0) →
    (∀ (i : IX) j d m k z, coefW (Φθ (.inl i) j) d m k z =
      if 0 ≤ z then sgn m i.1 *
        (bX i.1).repr (((B j d m k).coeff z.toNat) i.1) i.2 else 0) →
    (∀ (l : Fin (r - 1)) (i : IZ) j d m k z, coefW (Φθ (.inr ⟨i.1,l,i.2⟩) j) d m k z =
      if 0 ≤ z then sgn m i.1 *
        (bZ i.1).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
          ((C l j d m k).coeff z.toNat)) i.1) i.2 else 0) →
    IsUnit Aθ →
    (∀ i j, IsLoopBulkSubstitution p eW Vθ ((Φθ * Ring.inverse Aθ) i j) (ΨW i j)) →
    ∀ V U UW : K → S₀W, IsAdmissibleCoordinateInverse p eW maps.1 V →
    (∀ i, NovikovSuperSubstitution p eW V (target i) (U i)) →
    (∀ i d m k, (((UW i).coeff d).coeff m).coeff k =
      if (stride : ℤ) ∣ k then (((U i).coeff d).coeff m).coeff (k / stride) else 0) →
    let point (i : K) (l : L) (m : K →₀ ℕ) : ℂ :=
      if hl : l.1 ∈ Wdeg then (((UW i).coeff ⟨l.1, hl⟩).coeff m).coeff l.2 else 0
    let τZ (j : Fin (r - 1)) (l : L) (m : K →₀ ℕ) : HZ :=
      ∑ i : IZ, point (.inr ⟨i.1, j, i.2⟩) l m • φZ i +
        (if l = (0, -(stride : ℤ)) ∧ m = 0 then (((r - 1 : ℕ) : ℂ) * lambdaPhase r j.val) • 1 else 0) -
        (if l = 0 ∧ m = 0 then ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
          (masterCenterBranchShift X I r hr codimension j) else 0)
    let entry (i j : K) (q : ℕ) (l : L) (m : K →₀ ℕ) (n : ℕ) : ℂ :=
      if hl : l.1 ∈ Wdeg then sgn m q * coefW (ΨW i j) ⟨l.1, hl⟩ m l.2 n else 0
    ∀ (vX : K → L → (K →₀ ℕ) → Polynomial HX) (vZ : Fin (r - 1) → K → L → (K →₀ ℕ) → Polynomial HZ),
    (∀ j l m n, (vX j l m).coeff n = ∑ i : IX, entry (.inl i) j i.1 l m n • φX i) →
    (∀ t j l m n, (vZ t j l m).coeff n = ∑ i : IZ, entry (.inr ⟨i.1, t, i.2⟩) j i.1 l m n • φZ i) →
    let exZ (d : effectiveNumericalCurveClasses cn.1.structureMap) : L :=
      (((ex.2.2 d).1.1, 0), (stride : ℤ) * (ex.2.2 d).2)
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
    let vZ₀ (t : Fin (r - 1)) (j : K) (l : L) (m : K →₀ ℕ) : Polynomial HZ :=
      if hl : l.1 ∈ Wdeg then C t j ⟨l.1, hl⟩ m l.2 else 0
    (∀ dd, (exZ dd).1 ∈ Wdeg) ∧
    (∀ t l m, l.1 ∉ Wdeg → τZ_slice t l m = 0) ∧
    (∀ t l m, l.1 ∉ Wdeg → τZ t l m = 0) ∧
    (∀ t l m q, (τZ_slice t l m) q ≠ 0 → (Odd q ↔ Odd (m.sum fun i e => (e : ℤ) * deg i))) ∧
    (∀ t l m q, (τZ t l m) q ≠ 0 → (Odd q ↔ Odd (m.sum fun i e => (e : ℤ) * deg i))) ∧
    (∀ t a l m, {s : effectiveNumericalCurveClasses cn.1.structureMap × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
      (exZ s.1, 0) + s.2.1 + s.2.2.sum = (l, m) ∧
      τZ_slice t s.2.1.1 (s.2.1.2 + Finsupp.single a 1) ≠ 0 ∧
      ∀ y ∈ s.2.2, τZ_slice t y.1 y.2 ≠ 0}.Finite) ∧
    (∀ t a (d : Wdeg) m, ∃ low : ℤ, ∀ k < low,
      ∀ (dd : effectiveNumericalCurveClasses cn.1.structureMap)
        (φ : L × (K →₀ ℕ)) (Λ₁ : List (L × (K →₀ ℕ))),
      (exZ dd, 0) + φ + Λ₁.sum = ((d.val, k), m) →
      τZ_slice t φ.1 (φ.2 + Finsupp.single a 1) ≠ 0 →
      (∀ y ∈ Λ₁, τZ_slice t y.1 y.2 ≠ 0) → False) ∧
    (∀ t j a l m, {s : effectiveNumericalCurveClasses cn.1.structureMap × (L × (K →₀ ℕ)) × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
      (exZ s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.sum = (l, m) ∧
      vZ₀ t j s.2.1.1 s.2.1.2 ≠ 0 ∧
      τZ_slice t s.2.2.1.1 (s.2.2.1.2 + Finsupp.single a 1) ≠ 0 ∧
      ∀ y ∈ s.2.2.2, τZ_slice t y.1 y.2 ≠ 0}.Finite) ∧
    (∀ t l m, {s : effectiveNumericalCurveClasses cn.1.structureMap × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
      (exZ s.1, 0) + s.2.1 + s.2.2.sum = (l, m) ∧
      (τZ_slice t s.2.1.1 s.2.1.2 ≠ 0 ∨ s.2.1 = (0, 0)) ∧
      ∀ y ∈ s.2.2, τZ_slice t y.1 y.2 ≠ 0}.Finite) ∧
    (∀ t l m, {s : effectiveNumericalCurveClasses cn.1.structureMap × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
      (exZ s.1, 0) + s.2.1 + s.2.2.sum = (l, m) ∧
      (τZ t s.2.1.1 s.2.1.2 ≠ 0 ∨ s.2.1 = (0, 0)) ∧
      ∀ y ∈ s.2.2, τZ t y.1 y.2 ≠ 0}.Finite) ∧
    (∀ t (d : Wdeg) m, ∃ low : ℤ, ∀ k < low,
      ∀ (dd : effectiveNumericalCurveClasses cn.1.structureMap)
        (φ : L × (K →₀ ℕ)) (Λ₁ : List (L × (K →₀ ℕ))),
      (exZ dd, 0) + φ + Λ₁.sum = ((d.val, k), m) →
      (τZ_slice t φ.1 φ.2 ≠ 0 ∨ φ = (0, 0)) →
      (∀ y ∈ Λ₁, τZ_slice t y.1 y.2 ≠ 0) → False) ∧
    (∀ t (d : Wdeg) m, ∃ low : ℤ, ∀ k < low,
      ∀ (dd : effectiveNumericalCurveClasses cn.1.structureMap)
        (φ : L × (K →₀ ℕ)) (Λ₁ : List (L × (K →₀ ℕ))),
      (exZ dd, 0) + φ + Λ₁.sum = ((d.val, k), m) →
      (τZ t φ.1 φ.2 ≠ 0 ∨ φ = (0, 0)) →
      (∀ y ∈ Λ₁, τZ t y.1 y.2 ≠ 0) → False) ∧
    (∀ t j l m, {s : effectiveNumericalCurveClasses cn.1.structureMap × (L × (K →₀ ℕ)) × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
      (exZ s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.sum = (l, m) ∧
      vZ₀ t j s.2.1.1 s.2.1.2 ≠ 0 ∧
      (τZ_slice t s.2.2.1.1 s.2.2.1.2 ≠ 0 ∨ s.2.2.1 = (0, 0)) ∧
      ∀ y ∈ s.2.2.2, τZ_slice t y.1 y.2 ≠ 0}.Finite) ∧
    (∀ t j l m, {s : effectiveNumericalCurveClasses cn.1.structureMap × (L × (K →₀ ℕ)) × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
      (exZ s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.sum = (l, m) ∧
      vZ t j s.2.1.1 s.2.1.2 ≠ 0 ∧
      (τZ t s.2.2.1.1 s.2.2.1.2 ≠ 0 ∨ s.2.2.1 = (0, 0)) ∧
      ∀ y ∈ s.2.2.2, τZ t y.1 y.2 ≠ 0}.Finite) := by
  intro K IX IZ p deg uX uZ cn maps target Wdeg eW stride ex S₀W RW coefW sgn L HX HZ φX φZ
    hXt A B C Aθ Φθ ΨW Tθ Vθ hcols hTθ hAdmθ hAθ hΦinl hΦinr hIsUnit hSubLoop
    V0 U0 UW0 hAdm0 hNsub hUW point τZ entry vX vZ hvX hvZ exZ τZ_slice vZ₀
  classical
  have hstride_pos_nat : 0 < stride := by by_cases he : Even r <;> simp [stride, he]
  have hstride_pos : (0 : ℤ) < (stride : ℤ) := by exact_mod_cast hstride_pos_nat
  have he_pos := masterEffectiveEnergy_pos_and_finite X.over I r hr codimension
    ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g ampleW
  have hinv_pb : ∀ x : HZ, ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv) x = x :=
    comparison_center_inv_pullback X I r hr codimension
  have hhom_pb : ∀ x : OrdinaryCohomologyRing (ComplexPoint Z[X.over,I]) ℂ,
      ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom) x = x :=
    masterCenterNormalData_pullback_apply X I r hr codimension
  have horig_all := comparison_finiteness_origin X I r hr codimension g ampleX ampleW h bX bZ
    hUnitX hUnitZ frame P one hOne hP bXt hXt A B C Aθ Φθ ΨW Tθ Vθ hcols hTθ hAdmθ hAθ
    hΦinl hΦinr hIsUnit hSubLoop V0 U0 UW0 hAdm0 hNsub hUW vX vZ hvX hvZ
  obtain ⟨hU0_hom, hτX_origin, hτZ_origin, -, -, hτZ_par⟩ := horig_all
  have hfin_target_all := comparison_finiteness_fin X I r hr codimension g ampleX ampleW h bX bZ
    hUnitX hUnitZ frame P one hOne hP bXt hXt A B C Aθ Φθ ΨW Tθ Vθ hcols hTθ hAdmθ hAθ
    hΦinl hΦinr hIsUnit hSubLoop V0 U0 UW0 hAdm0 hNsub hUW vX vZ hvX hvZ
    hU0_hom hτX_origin hτZ_origin
  obtain ⟨-, -, hfin_Z_target_base⟩ := hfin_target_all
  have hτZ_slice_repr := slice_bulk_center_ramified_repr X I r hr codimension g ampleW h
    bX bZ hUnitX hUnitZ frame P one hOne hP bXt
  obtain ⟨ρ, hρnn, hρpos, hρfin⟩ := slice_bulk_positive_energy X I r hr codimension g ampleW K
  obtain ⟨-, hexZ_mem, -, -, hexZ_fib, -⟩ := slice_bulk_exponent_fibers X I r hr codimension g
  have hexZ_fst : ∀ dd, (exZ dd).1 = (ex.2.2 dd).1 := fun dd =>
    Prod.ext rfl (by
      have h1 := congrArg Prod.snd (masterFourierNovikovExponents_center_fst_apply X I r hr codimension g dd)
      simpa using h1.symm)
  have hτZ_slice_supp : ∀ t l m, l.1 ∉ Wdeg → τZ_slice t l m = 0 := fun t l m hl => by
    dsimp only [τZ_slice]; rw [ite_eq_right (fun hc => hl hc.1)]
  have hτZ_supp : ∀ t l m, l.1 ∉ Wdeg → τZ t l m = 0 := fun t l m hl => by
    dsimp only [τZ]
    have h1 : (∑ i : IZ, point (.inr ⟨i.1, t, i.2⟩) l m • φZ i) = 0 :=
      Finset.sum_eq_zero fun i _ => by dsimp only [point]; rw [dite_eq_right hl, zero_smul]
    have h2 : ¬ (l = (0, -(stride : ℤ)) ∧ m = 0) := fun hc => hl (by rw [hc.1]; exact Wdeg.zero_mem)
    have h3 : ¬ (l = 0 ∧ m = 0) := fun hc => hl (by rw [hc.1]; exact Wdeg.zero_mem)
    rw [h1, ite_eq_right h2, ite_eq_right h3]; simp
  let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
  let sliceDeg : K → ℤ := Sum.elim
    (fun i : IX => (i.1 : ℤ))
    (fun i : Σ q, Fin (r - 1) × ιZ q => (i.1 : ℤ) + 2 * (i.2.1.val : ℤ) + 2)
  have hhom := finiteSliceNormalizedSeries_homogeneous X I r hr codimension g h bX bZ uX uZ N
    frame.basis one frame.degree hOne frame.homogeneous P hP bXt hXt ampleW
  have : IsIntegral X.over.left := X.isIntegral
  have : Smooth X.over.hom := X.smooth
  have : SmoothOfRelativeDimension cn.2.2.1 (Z[X.over,I]).hom := cn.2.2.2.1
  have : T2Space (ComplexPoint Z[X.over,I]) := cn.2.2.2.2.2.2.2.2.1
  have : SecondCountableTopology (ComplexPoint Z[X.over,I]) := cn.2.2.2.2.2.2.2.2.2.1
  have hpar_origin := divisorBranch_slice_finiteness_Z_par_origin X I r hr codimension g ampleX ampleW h bX bZ hUnitX hUnitZ frame P one hOne hP bXt hXt A B C Aθ Φθ ΨW Tθ Vθ hcols hTθ hAdmθ hAθ hΦinl hΦinr hIsUnit hSubLoop V0 U0 UW0 hAdm0 hNsub hUW vX vZ hvX hvZ
  obtain ⟨hτZ_slice_par, hτZ_slice_origin⟩ := hpar_origin
  let monoW : (N₁[X.over] × (Fin 3 → ℤ)) → (K →₀ ℕ) → ℤ :=
    fun l m => lat.1.2.2.2 l + m.sum (fun α e => (e : ℤ) * (2 - sliceDeg α))
  let Nbound : (N₁[X.over] × (Fin 3 → ℤ)) → (K →₀ ℕ) → ℕ :=
    fun l m => (∑ i : K, Int.natAbs ((stride : ℤ) * (monoW l m - (2 - deg i)))) + stride + 1
  have hNbound_of_eq : ∀ (l : N₁[X.over] × (Fin 3 → ℤ)) (m : K →₀ ℕ) (k : ℤ) (i : K),
      (stride : ℤ) ∣ k →
      lat.1.2.2.2 l - 2 * (k / stride) + m.sum (fun α e => (e : ℤ) * (2 - sliceDeg α)) = 2 - deg i →
      -((Nbound l m : ℕ) : ℤ) ≤ k := by
    intro l m k i hdiv h1
    have h2j : 2 * (k / stride) = monoW l m - (2 - deg i) := by dsimp only [monoW]; linarith
    have h2k : 2 * k = (stride : ℤ) * (monoW l m - (2 - deg i)) := by
      calc 2 * k = 2 * ((stride : ℤ) * (k / stride)) := by rw [Int.mul_ediv_cancel' hdiv]
        _ = (stride : ℤ) * (2 * (k / stride)) := by ring
        _ = (stride : ℤ) * (monoW l m - (2 - deg i)) := by rw [h2j]
    have habs : -((Int.natAbs ((stride : ℤ) * (monoW l m - (2 - deg i))) : ℕ) : ℤ) ≤ 2 * k := by
      rw [h2k]; omega
    have hs : Int.natAbs ((stride : ℤ) * (monoW l m - (2 - deg i))) ≤ Nbound l m := by
      dsimp only [Nbound]
      have := Finset.single_le_sum (f := fun j => Int.natAbs ((stride : ℤ) * (monoW l m - (2 - deg j))))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    omega
  choose boundC _ _ _ hCex _ using fun t : Fin (r - 1) =>
    geometricFourierUnitFactorization_center_bound X I r hr codimension g N
      frame.basis one frame.degree P hP t
  let boundZ (t : Fin (r - 1)) (l : N₁[X.over] × (Fin 3 → ℤ)) (m : K →₀ ℕ) : ℕ :=
    if l = 0 ∧ m = 0 then 0 else max (Nbound l m) (if m = 0 then stride * boundC t l 0 else 0)
  have hexZ_low : ∀ t dd, -((boundZ t (exZ dd).1 0 : ℕ) : ℤ) ≤ (exZ dd).2 := by
    intro t dd
    by_cases h0 : (exZ dd).1 = 0
    · have hdd0 : dd = 0 :=
        (masterFourierNovikovExponents_center_eq_zero X I r hr codimension g).2 dd (by rw [← hexZ_fst]; exact h0)
      subst hdd0
      have hq0 : (exZ 0).2 = 0 := by
        dsimp only [exZ]
        rw [congrArg Prod.snd (masterFourierNovikovExponents_center_eq_zero X I r hr codimension g).1]; simp
      rw [hq0]; omega
    · have hb : boundZ t (exZ dd).1 0 = max (Nbound (exZ dd).1 0) (stride * boundC t (exZ dd).1 0) := by
        dsimp only [boundZ]; rw [ite_eq_right (fun hc => h0 hc.1), ite_eq_left rfl]
      rw [hb]
      have hC := hCex t dd; rw [← hexZ_fst dd] at hC
      have hmul := Int.mul_le_mul_of_nonneg_left hC (le_of_lt hstride_pos)
      have hmax : ((stride * boundC t (exZ dd).1 0 : ℕ) : ℤ) ≤
          ((max (Nbound (exZ dd).1 0) (stride * boundC t (exZ dd).1 0) : ℕ) : ℤ) := by
        exact_mod_cast Nat.le_max_right _ _
      change -((max (Nbound (exZ dd).1 0) (stride * boundC t (exZ dd).1 0) : ℕ) : ℤ) ≤ (stride : ℤ) * (ex.2.2 dd).2
      push_cast at hmul hmax ⊢; linarith
  have hτZ_slice_low : ∀ t l m k, k < -((boundZ t l m : ℕ) : ℤ) → τZ_slice t (l, k) m = 0 := by
    intro t l m k hk
    by_cases h0 : l = 0 ∧ m = 0
    · rw [h0.1, h0.2]
      exact hτZ_slice_origin t k (by dsimp only [boundZ] at hk; rw [ite_eq_left h0] at hk; omega)
    · by_cases hl : l ∈ Wdeg
      · have hkN : k < -((Nbound l m : ℕ) : ℤ) := by
          dsimp only [boundZ] at hk; rw [ite_eq_right h0] at hk
          have : (Nbound l m : ℤ) ≤ (max (Nbound l m) (if m = 0 then stride * boundC t l 0 else 0) : ℕ) := by
            exact_mod_cast Nat.le_max_left _ _
          linarith
        refine DirectSum.ext fun q => (bZ q).repr.injective (Finsupp.ext fun i2 => ?_)
        have h0z : (bZ q).repr ((0 : HZ) q) i2 = 0 := by
          change (bZ q).repr 0 i2 = 0; rw [map_zero, Finsupp.zero_apply]
        rw [h0z, ← hinv_pb (τZ_slice t (l, k) m)]
        have hrep := hτZ_slice_repr t ⟨q, i2⟩ ⟨l, hl⟩ m k
        have hnot0 : ¬ ((⟨l, hl⟩ : Wdeg) = 0 ∧ k = 0 ∧ m = 0) := fun hc => h0 ⟨congrArg Subtype.val hc.1, hc.2.2⟩
        have hnot1 : ¬ ((⟨l, hl⟩ : Wdeg) = 0 ∧ k = -(stride : ℤ) ∧ m = 0) :=
          fun hc => h0 ⟨congrArg Subtype.val hc.1, hc.2.2⟩
        rw [ite_eq_right hnot0, ite_eq_right hnot1, add_zero, sub_zero] at hrep
        have hgoal : (bZ q).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
            (τZ_slice t (l, k) m)) q) i2 =
            (if (stride : ℤ) ∣ k then (((maps.2.2 t ⟨q, i2⟩).coeff ⟨l, hl⟩).coeff m).coeff (k / stride) else 0) := by
          exact hrep.symm
        refine hgoal.trans ?_
        by_cases hdiv : (stride : ℤ) ∣ k
        · rw [ite_eq_left hdiv]
          by_contra hne
          have hdeg_eq : lat.1.2.2.2 l - 2 * (k / stride) + m.sum (fun α e => (e : ℤ) * (2 - sliceDeg α)) =
              2 - deg (.inr ⟨q, t, i2⟩) := by
            by_contra hne'; exact hne (hhom.2.2 t ⟨q, i2⟩ ⟨l, hl⟩ m (k / stride) hne')
          have hge := hNbound_of_eq l m k (.inr ⟨q, t, i2⟩) hdiv hdeg_eq
          omega
        · rw [ite_eq_right hdiv]
      · exact hτZ_slice_supp t _ _ hl
  have hτZ_low : ∀ t l m k, k < -((boundZ t l m : ℕ) : ℤ) → τZ t (l, k) m = 0 := by
    intro t l m k hk
    by_cases h0 : l = 0 ∧ m = 0
    · rw [h0.1, h0.2]
      exact hτZ_origin t k (by dsimp only [boundZ] at hk; rw [ite_eq_left h0] at hk; omega)
    · by_cases hl : l ∈ Wdeg
      · have hkN : k < -((Nbound l m : ℕ) : ℤ) := by
          dsimp only [boundZ] at hk; rw [ite_eq_right h0] at hk
          have : (Nbound l m : ℤ) ≤ (max (Nbound l m) (if m = 0 then stride * boundC t l 0 else 0) : ℕ) := by
            exact_mod_cast Nat.le_max_left _ _
          linarith
        dsimp only [τZ]
        have h1 : (∑ i : IZ, point (.inr ⟨i.1, t, i.2⟩) (l, k) m • φZ i) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          have hp0 : point (.inr ⟨i.1, t, i.2⟩) (l, k) m = 0 := by
            dsimp only [point]; rw [dite_eq_left hl, hUW (.inr ⟨i.1, t, i.2⟩) ⟨l, hl⟩ m k]
            by_cases hdiv : (stride : ℤ) ∣ k
            · rw [ite_eq_left hdiv]
              by_contra hne
              have hge := hNbound_of_eq l m k (.inr ⟨i.1, t, i.2⟩) hdiv
                (hU0_hom (.inr ⟨i.1, t, i.2⟩) ⟨l, hl⟩ m (k / stride) hne)
              omega
            · rw [ite_eq_right hdiv]
          rw [hp0, zero_smul]
        have h2 : ¬ ((l, k) = (0, -(stride : ℤ)) ∧ m = 0) := fun hc => h0 ⟨congrArg Prod.fst hc.1, hc.2⟩
        have h3 : ¬ ((l, k) = 0 ∧ m = 0) := fun hc => h0 ⟨congrArg Prod.fst hc.1, hc.2⟩
        rw [h1, ite_eq_right h2, ite_eq_right h3]; simp
      · exact hτZ_supp t _ _ hl
  have hvZ₀_low : ∀ t j l m, ∃ low : ℤ, ∀ k < low, vZ₀ t j (l, k) m = 0 := by
    intro t j l m
    by_cases hl : l ∈ Wdeg
    · choose lowi hlowi using fun i : IZ =>
        laurentSeries_coeff_low (((Φθ (.inr ⟨i.1, t, i.2⟩) j).coeff ⟨l, hl⟩).coeff m)
      refine ⟨-((∑ i : IZ, Int.natAbs (lowi i) : ℕ) : ℤ), fun k hk => ?_⟩
      dsimp only [vZ₀]; rw [dite_eq_left hl]
      apply AddMonoidAlgebra.ext
      refine Finsupp.ext fun n => ?_
      refine DirectSum.ext fun q => (bZ q).repr.injective (Finsupp.ext fun i2 => ?_)
      have h0z : (bZ q).repr (((0 : Polynomial HZ).coeff n) q) i2 = 0 := by
        change (bZ q).repr 0 i2 = 0; rw [map_zero, Finsupp.zero_apply]
      rw [h0z, ← hinv_pb ((C t j ⟨l, hl⟩ m k).coeff n)]
      have hle : Int.natAbs (lowi ⟨q, i2⟩) ≤ ∑ i : IZ, Int.natAbs (lowi i) :=
        Finset.single_le_sum (f := fun i : IZ => Int.natAbs (lowi i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      have hki : k < lowi ⟨q, i2⟩ := by omega
      have hc0 := congrArg (fun p' : LaurentPolynomial ℂ => p'.coeff (n : ℤ)) (hlowi ⟨q, i2⟩ k hki)
      change coefW (Φθ (.inr ⟨q, t, i2⟩) j) ⟨l, hl⟩ m k (n : ℤ) = 0 at hc0
      rw [hΦinr t ⟨q, i2⟩ j ⟨l, hl⟩ m k (n : ℤ), ite_eq_left (Int.natCast_nonneg n), Int.toNat_natCast] at hc0
      have hsgn_ne : sgn m q ≠ 0 := by dsimp only [sgn]; exact pow_ne_zero _ (by norm_num)
      exact (mul_eq_zero.mp hc0).resolve_left hsgn_ne
    · refine ⟨0, fun k _ => ?_⟩; dsimp only [vZ₀]; rw [dite_eq_right hl]
  obtain ⟨iX0, _⟩ := hUnitX
  let a₀ : K := .inl ⟨0, iX0⟩
  obtain ⟨iZ0, _⟩ := hUnitZ
  have hcZ_ne : φZ ⟨0, iZ0⟩ ≠ 0 := by
    intro h0
    let c0 : HZ →ₗ[ℂ] ℂ := ((bZ 0).coord iZ0).comp
      (DirectSum.component ℂ ℕ (fun n => Hℂ (TopCat.of (ComplexPoint cn.1.over)) n) 0)
    have hc0 : c0 (φZ ⟨0, iZ0⟩) = 0 := by
      rw [h0]
      exact map_zero c0
    dsimp only [φZ] at hc0
    rw [hhom_pb] at hc0
    have hval : c0 (DirectSum.of (fun n : ℕ =>
        Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) n) 0 ((bZ 0) iZ0)) = 1 := by
      change (bZ 0).repr ((DirectSum.of (fun n : ℕ =>
        Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) n) 0 ((bZ 0) iZ0)) 0) iZ0 = 1
      rw [DirectSum.of_eq_same, Module.Basis.repr_self, Finsupp.single_eq_same]
    rw [hval] at hc0
    exact one_ne_zero hc0
  have hdiv_fin_of_base : ∀ (τ' : L → (K →₀ ℕ) → HZ) (v' : L → (K →₀ ℕ) → Polynomial HZ) (l : L) (m : K →₀ ℕ),
      {s : effectiveNumericalCurveClasses cn.1.structureMap × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
        v' s.2.1.1 s.2.1.2 ≠ 0 ∧ (∀ y ∈ s.2.2, τ' y.1 y.2 ≠ 0) ∧
        (exZ s.1, 0) + s.2.1 + s.2.2.sum = (l, m)}.Finite →
      {s : effectiveNumericalCurveClasses cn.1.structureMap × (L × (K →₀ ℕ)) × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
        (exZ s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.sum = (l, m) ∧
        v' s.2.1.1 s.2.1.2 ≠ 0 ∧ (τ' s.2.2.1.1 s.2.2.1.2 ≠ 0 ∨ s.2.2.1 = (0, 0)) ∧
        ∀ y ∈ s.2.2.2, τ' y.1 y.2 ≠ 0}.Finite := by
    intro τ' v' l m hbase
    let S1 := {s : effectiveNumericalCurveClasses cn.1.structureMap × (L × (K →₀ ℕ)) × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
      (exZ s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.sum = (l, m) ∧
      v' s.2.1.1 s.2.1.2 ≠ 0 ∧ τ' s.2.2.1.1 s.2.2.1.2 ≠ 0 ∧ ∀ y ∈ s.2.2.2, τ' y.1 y.2 ≠ 0}
    let S2 := {s : effectiveNumericalCurveClasses cn.1.structureMap × (L × (K →₀ ℕ)) × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
      (exZ s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.sum = (l, m) ∧
      v' s.2.1.1 s.2.1.2 ≠ 0 ∧ s.2.2.1 = (0, 0) ∧ ∀ y ∈ s.2.2.2, τ' y.1 y.2 ≠ 0}
    have hS1 : S1.Finite := by
      let f1 : effectiveNumericalCurveClasses cn.1.structureMap × (L × (K →₀ ℕ)) × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) →
          effectiveNumericalCurveClasses cn.1.structureMap × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) :=
        fun s => (s.1, s.2.1, s.2.2.1 :: s.2.2.2)
      refine Set.Finite.of_finite_image (f := f1) (hbase.subset ?_) ?_
      · rintro _ ⟨s, ⟨hsum, hv, hφ, hΛ⟩, rfl⟩
        refine ⟨hv, fun y hy => by rcases List.mem_cons.mp hy with rfl | hy'; exacts [hφ, hΛ y hy'], ?_⟩
        dsimp only [f1]; rw [List.sum_cons, ← add_assoc]; exact hsum
      · rintro ⟨a1, b1, c1, d1⟩ _ ⟨a2, b2, c2, d2⟩ _ h; cases h; rfl
    have hS2 : S2.Finite := by
      let f2 : effectiveNumericalCurveClasses cn.1.structureMap × (L × (K →₀ ℕ)) × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) →
          effectiveNumericalCurveClasses cn.1.structureMap × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) :=
        fun s => (s.1, s.2.1, s.2.2.2)
      refine Set.Finite.of_finite_image (f := f2) (hbase.subset ?_) ?_
      · rintro _ ⟨s, ⟨hsum, hv, hφ0, hΛ⟩, rfl⟩
        refine ⟨hv, hΛ, ?_⟩
        dsimp only [f2]; rw [hφ0, show ((0 : L), (0 : K →₀ ℕ)) = 0 from rfl, add_zero] at hsum; exact hsum
      · rintro ⟨a1, b1, c1, d1⟩ ⟨_, _, h1, _⟩ ⟨a2, b2, c2, d2⟩ ⟨_, _, h2, _⟩ h
        cases h; exact Prod.ext rfl (Prod.ext rfl (Prod.ext (h1.trans h2.symm) rfl))
    refine (hS1.union hS2).subset ?_
    rintro s ⟨hsum, hv, hφ | hφ, hΛ⟩
    · exact Or.inl ⟨hsum, hv, hφ, hΛ⟩
    · exact Or.inr ⟨hsum, hv, hφ, hΛ⟩
  have hlow_div_of_bulk : ∀ (t : Fin (r - 1)) (τ' : L → (K →₀ ℕ) → HZ)
      (_ : ∀ l m, l.1 ∉ Wdeg → τ' l m = 0)
      (_ : ∀ l m k, k < -((boundZ t l m : ℕ) : ℤ) → τ' (l, k) m = 0)
      (_ : ∀ k ≤ 0, τ' (0, k) 0 = 0),
      ∀ (d : Wdeg) (m : K →₀ ℕ), ∃ low : ℤ, ∀ k < low,
        ∀ (dd : effectiveNumericalCurveClasses cn.1.structureMap)
          (φ : L × (K →₀ ℕ)) (Λ₁ : List (L × (K →₀ ℕ))),
        (exZ dd, 0) + φ + Λ₁.sum = ((d.val, k), m) →
        (τ' φ.1 φ.2 ≠ 0 ∨ φ = (0, 0)) →
        (∀ y ∈ Λ₁, τ' y.1 y.2 ≠ 0) → False := by
    intro t τ' hτs hτl hτo d m
    let τ_aux : L → (K →₀ ℕ) → HZ := fun l m => if l = 0 ∧ m = Finsupp.single a₀ 1 then φZ ⟨0, iZ0⟩ else τ' l m
    have hτ_aux_s : ∀ l m, l.1 ∉ Wdeg → τ_aux l m = 0 := fun l m hl => by
      dsimp only [τ_aux]; rw [ite_eq_right (fun hc => hl (by rw [hc.1]; exact Wdeg.zero_mem))]; exact hτs l m hl
    have hτ_aux_l : ∀ l m k, k < -((boundZ t l m : ℕ) : ℤ) → τ_aux (l, k) m = 0 := fun l m k hk => by
      dsimp only [τ_aux]; have hk0 : k ≠ 0 := by omega
      rw [ite_eq_right (fun hc => hk0 (congrArg Prod.snd hc.1))]; exact hτl l m k hk
    have hτ_aux_o : ∀ k ≤ 0, τ_aux (0, k) 0 = 0 := fun k hk => by
      dsimp only [τ_aux]
      have hne : (0 : K →₀ ℕ) ≠ Finsupp.single a₀ 1 := fun hc => by
        have := congrArg (fun f : K →₀ ℕ => f a₀) hc; simp at this
      rw [ite_eq_right (fun hc => hne hc.2)]; exact hτo k hk
    obtain ⟨low, hlow⟩ := slice_bulk_laurent_lower_bound Wdeg ρ hρnn hρpos hρfin cn.1 exZ τ_aux (boundZ t)
      hexZ_mem (hexZ_low t) hτ_aux_s hτ_aux_l hτ_aux_o a₀ d m
    refine ⟨low, fun k hk dd φ Λ₁ hsum hφ hΛ => ?_⟩
    have haux_ne : ∀ y : L × (K →₀ ℕ), τ' y.1 y.2 ≠ 0 → τ_aux y.1 y.2 ≠ 0 := fun y hy => by
      dsimp only [τ_aux]; by_cases hc : y.1 = 0 ∧ y.2 = Finsupp.single a₀ 1
      · rw [ite_eq_left hc]; exact hcZ_ne
      · rw [ite_eq_right hc]; exact hy
    have h0_ne : τ_aux 0 (0 + Finsupp.single a₀ 1) ≠ 0 := by
      dsimp only [τ_aux]; rw [zero_add, ite_eq_left ⟨rfl, rfl⟩]; exact hcZ_ne
    rcases hφ with hφne | hφ0
    · exact hlow k hk dd ((0 : L), (0 : K →₀ ℕ)) (φ :: Λ₁)
        (by rw [show ((0 : L), (0 : K →₀ ℕ)) = 0 from rfl, add_zero, List.sum_cons, ← add_assoc]; exact hsum) h0_ne
        (fun y hy => by rcases List.mem_cons.mp hy with rfl | hy'; exacts [haux_ne _ hφne, haux_ne _ (hΛ y hy')])
    · refine hlow k hk dd φ Λ₁ hsum ?_ (fun y hy => haux_ne _ (hΛ y hy))
      simpa only [hφ0] using h0_ne
  have hfin_Z_slice_const : ∀ t l m, {s : effectiveNumericalCurveClasses cn.1.structureMap × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
      (if s.2.1.1 = 0 ∧ s.2.1.2 = 0 then (Polynomial.C (φZ ⟨0, iZ0⟩) : Polynomial HZ) else 0) ≠ 0 ∧
      (∀ y ∈ s.2.2, τZ_slice t y.1 y.2 ≠ 0) ∧
      (exZ s.1, 0) + s.2.1 + s.2.2.sum = (l, m)}.Finite := fun t l m =>
    finite_admissible_of_pole_cone cn.1 exZ Wdeg ρ hρpos hρfin (boundZ t) (by simp [boundZ]) hexZ_fib hexZ_mem (hexZ_low t)
      (τZ_slice t) (hτZ_slice_supp t) (hτZ_slice_low t) (hτZ_slice_origin t 0 le_rfl)
      (fun l' m' => if l' = 0 ∧ m' = 0 then Polynomial.C (φZ ⟨0, iZ0⟩) else 0)
      (fun l' m' hl' => ite_eq_right (fun hc => hl' (by rw [hc.1]; exact Wdeg.zero_mem)))
      (fun _ _ => ⟨0, fun k hk => ite_eq_right (fun hc => by have hk0 : k = 0 := congrArg Prod.snd hc.1; omega)⟩) l m
  have hfin_Z_target_const : ∀ t l m, {s : effectiveNumericalCurveClasses cn.1.structureMap × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
      (if s.2.1.1 = 0 ∧ s.2.1.2 = 0 then (Polynomial.C (φZ ⟨0, iZ0⟩) : Polynomial HZ) else 0) ≠ 0 ∧
      (∀ y ∈ s.2.2, τZ t y.1 y.2 ≠ 0) ∧
      (exZ s.1, 0) + s.2.1 + s.2.2.sum = (l, m)}.Finite := fun t l m =>
    finite_admissible_of_pole_cone cn.1 exZ Wdeg ρ hρpos hρfin (boundZ t) (by simp [boundZ]) hexZ_fib hexZ_mem (hexZ_low t)
      (τZ t) (hτZ_supp t) (hτZ_low t) (hτZ_origin t 0 le_rfl)
      (fun l' m' => if l' = 0 ∧ m' = 0 then Polynomial.C (φZ ⟨0, iZ0⟩) else 0)
      (fun l' m' hl' => ite_eq_right (fun hc => hl' (by rw [hc.1]; exact Wdeg.zero_mem)))
      (fun _ _ => ⟨0, fun k hk => ite_eq_right (fun hc => by have hk0 : k = 0 := congrArg Prod.snd hc.1; omega)⟩) l m
  have hfin_Z_slice_v0_base : ∀ t j l m, {s : effectiveNumericalCurveClasses cn.1.structureMap × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
      vZ₀ t j s.2.1.1 s.2.1.2 ≠ 0 ∧ (∀ y ∈ s.2.2, τZ_slice t y.1 y.2 ≠ 0) ∧
      (exZ s.1, 0) + s.2.1 + s.2.2.sum = (l, m)}.Finite := fun t j l m =>
    finite_admissible_of_pole_cone cn.1 exZ Wdeg ρ hρpos hρfin (boundZ t) (by simp [boundZ]) hexZ_fib hexZ_mem (hexZ_low t)
      (τZ_slice t) (hτZ_slice_supp t) (hτZ_slice_low t) (hτZ_slice_origin t 0 le_rfl)
      (vZ₀ t j) (fun l' m' hl' => by dsimp only [vZ₀]; rw [dite_eq_right hl']) (hvZ₀_low t j) l m
  refine ⟨hexZ_mem, hτZ_slice_supp, hτZ_supp, hτZ_slice_par, hτZ_par, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t a l m
    have h4 := finite_bulk_derivative_terms exZ (τZ_slice t)
      (fun l' m' => if l' = 0 ∧ m' = 0 then (Polynomial.C (φZ ⟨0, iZ0⟩) : Polynomial HZ) else 0)
      a l m (hfin_Z_slice_const t l (m + Finsupp.single a 1))
    let ι3 : effectiveNumericalCurveClasses cn.1.structureMap × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) →
        effectiveNumericalCurveClasses cn.1.structureMap × (L × (K →₀ ℕ)) × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) :=
      fun s => (s.1, (0, 0), s.2.1, s.2.2)
    refine Set.Finite.of_finite_image (f := ι3) (h4.subset ?_) (by rintro ⟨a1, b1, c1⟩ _ ⟨a2, b2, c2⟩ _ h; cases h; rfl)
    rintro _ ⟨s, ⟨hsum, hφ, hΛ⟩, rfl⟩
    exact ⟨by dsimp only [ι3]; rw [show ((0 : L), (0 : K →₀ ℕ)) = 0 from rfl, add_zero]; exact hsum,
      by rw [ite_eq_left ⟨rfl, rfl⟩]; exact Polynomial.C_ne_zero.mpr hcZ_ne, hφ, hΛ⟩
  · exact fun t => slice_bulk_laurent_lower_bound Wdeg ρ hρnn hρpos hρfin cn.1 exZ (τZ_slice t) (boundZ t)
      hexZ_mem (hexZ_low t) (hτZ_slice_supp t) (hτZ_slice_low t) (hτZ_slice_origin t)
  · exact fun t j a l m => finite_bulk_derivative_terms exZ (τZ_slice t) (vZ₀ t j) a l m
      (hfin_Z_slice_v0_base t j l (m + Finsupp.single a 1))
  · intro t l m
    have h4 := hdiv_fin_of_base (τZ_slice t)
      (fun l' m' => if l' = 0 ∧ m' = 0 then (Polynomial.C (φZ ⟨0, iZ0⟩) : Polynomial HZ) else 0)
      l m (hfin_Z_slice_const t l m)
    let ι3 : effectiveNumericalCurveClasses cn.1.structureMap × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) →
        effectiveNumericalCurveClasses cn.1.structureMap × (L × (K →₀ ℕ)) × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) :=
      fun s => (s.1, (0, 0), s.2.1, s.2.2)
    refine Set.Finite.of_finite_image (f := ι3) (h4.subset ?_) (by rintro ⟨a1, b1, c1⟩ _ ⟨a2, b2, c2⟩ _ h; cases h; rfl)
    rintro _ ⟨s, ⟨hsum, hφ, hΛ⟩, rfl⟩
    exact ⟨by dsimp only [ι3]; rw [show ((0 : L), (0 : K →₀ ℕ)) = 0 from rfl, add_zero]; exact hsum,
      by rw [ite_eq_left ⟨rfl, rfl⟩]; exact Polynomial.C_ne_zero.mpr hcZ_ne, hφ, hΛ⟩
  · intro t l m
    have h4 := hdiv_fin_of_base (τZ t)
      (fun l' m' => if l' = 0 ∧ m' = 0 then (Polynomial.C (φZ ⟨0, iZ0⟩) : Polynomial HZ) else 0)
      l m (hfin_Z_target_const t l m)
    let ι3 : effectiveNumericalCurveClasses cn.1.structureMap × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) →
        effectiveNumericalCurveClasses cn.1.structureMap × (L × (K →₀ ℕ)) × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) :=
      fun s => (s.1, (0, 0), s.2.1, s.2.2)
    refine Set.Finite.of_finite_image (f := ι3) (h4.subset ?_) (by rintro ⟨a1, b1, c1⟩ _ ⟨a2, b2, c2⟩ _ h; cases h; rfl)
    rintro _ ⟨s, ⟨hsum, hφ, hΛ⟩, rfl⟩
    exact ⟨by dsimp only [ι3]; rw [show ((0 : L), (0 : K →₀ ℕ)) = 0 from rfl, add_zero]; exact hsum,
      by rw [ite_eq_left ⟨rfl, rfl⟩]; exact Polynomial.C_ne_zero.mpr hcZ_ne, hφ, hΛ⟩
  · exact fun t => hlow_div_of_bulk t (τZ_slice t) (hτZ_slice_supp t) (hτZ_slice_low t) (hτZ_slice_origin t)
  · exact fun t => hlow_div_of_bulk t (τZ t) (hτZ_supp t) (hτZ_low t) (hτZ_origin t)
  · exact fun t j l m => hdiv_fin_of_base (τZ_slice t) (vZ₀ t j) l m (hfin_Z_slice_v0_base t j l m)
  · exact fun t j l m => hdiv_fin_of_base (τZ t) (vZ t j) l m (hfin_Z_target_base t j l m)

end HodgeAtoms
