module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation
public import HodgeAtoms.Nodes.«def».iritani.coordinate_inverse
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_connection_data
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.divisor_prime
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_blowup_map
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_base_map
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_master_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
public import TauCeti.RingTheory.HahnSeries.Map
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.homogeneous_basis_inputs
import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes.degree
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.degrees
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.initial
import HodgeAtoms.Nodes.«def».iritani.finite_slice_comparison_columns.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values_phi
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values_phi_e0
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_origin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.regular_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_bounds
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.slice_bulk_ramified_repr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.positive_energy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.exponent_fibers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.blowup_lower_bound
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.blowup_product_bound
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.finite_bulk_derivative_terms
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.bulk_star_matrix
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.source_comparison.cohomology_bases
import Mathlib.Data.Fintype.EquivFin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.slice_bulk_rightConv_finsum_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.slice_bulk_blowup_finite
public noncomputable section

open TauCeti.AlgebraicGeometry.Chow (cyclesOfDimension cycleClass mem_cyclesOfDimension_iff mem_pointsOfDimension)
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

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
local notation "A∞" => LaurentSeries (LaurentPolynomial ℂ)

/-- The target and restricted blowup bulk points have the requested parity. For each effective degree and monomial the restricted point has a bounded interval of Laurent exponents. -/
@[blueprint "HodgeAtoms.slice_bulk_blowup_inputs"]
theorem slice_bulk_blowup_inputs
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
    let ex := masterFourierNovikovExponents X I r hr codimension g
    let S₀W := 𝒮(p,eW,LaurentSeries ℂ)
    let RW := 𝒮(p,eW,LaurentSeries (LaurentPolynomial ℂ))
    let coefW (a : RW) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
    let sgn (m : K →₀ ℕ) (i : ℕ) : ℂ := (-1) ^ (TauCeti.oddDegree p m * i)
    let L := (N₁[X.over] × (Fin 3 → ℤ)) × ℤ
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let HY := OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ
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
    -- the points, with the constant divisor of a branch moved into the character
    let point (i : K) (l : L) (m : K →₀ ℕ) : ℂ :=
      if hl : l.1 ∈ Wdeg then (((UW i).coeff ⟨l.1, hl⟩).coeff m).coeff l.2 else 0
    let τY (l : L) (m : K →₀ ℕ) : HY := if l = 0 then ∑ a, if m = Finsupp.single a 1 then bXt a else 0 else 0
    let τX (l : L) (m : K →₀ ℕ) : HX := ∑ i, point (.inl i) l m • φX i
    let τZ (j : Fin (r - 1)) (l : L) (m : K →₀ ℕ) : HZ :=
      ∑ i : IZ, point (.inr ⟨i.1, j, i.2⟩) l m • φZ i +
        (if l = (0, -(stride : ℤ)) ∧ m = 0 then (((r - 1 : ℕ) : ℂ) * lambdaPhase r j.val) • 1 else 0) -
        (if l = 0 ∧ m = 0 then ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
          (masterCenterBranchShift X I r hr codimension j) else 0)
    -- the comparison in families: the bulk monomial is to the left of the class
    let entry (i j : K) (q : ℕ) (l : L) (m : K →₀ ℕ) (n : ℕ) : ℂ :=
      if hl : l.1 ∈ Wdeg then sgn m q * coefW (ΨW i j) ⟨l.1, hl⟩ m l.2 n else 0
    ∀ (vX : K → L → (K →₀ ℕ) → Polynomial HX) (vZ : Fin (r - 1) → K → L → (K →₀ ℕ) → Polynomial HZ),
    (∀ j l m n, (vX j l m).coeff n = ∑ i : IX, entry (.inl i) j i.1 l m n • φX i) →
    (∀ t j l m n, (vZ t j l m).coeff n = ∑ i : IZ, entry (.inr ⟨i.1, t, i.2⟩) j i.1 l m n • φZ i) →
    let sign (u m : K →₀ ℕ) : ℤ := if u ≤ m ∧ ∀ i, Odd (deg i) → m i ≤ 1 then
      bulkKoszulSign deg (u.toMultiset.sort ++ (m - u).toMultiset.sort).get else 0
    let imageX (w : L → (K →₀ ℕ) → Polynomial HY) (l : L) (m : K →₀ ℕ) : Polynomial HX :=
      ∑ᶠ s : L × (K →₀ ℕ), sign s.2 m •
        ∑ i, bXt.repr ((w s.1 s.2).coeff 0) i • vX i (l - s.1) (m - s.2)
    let imageZ (t : Fin (r - 1)) (w : L → (K →₀ ℕ) → Polynomial HY) (l : L) (m : K →₀ ℕ) : Polynomial HZ :=
      ∑ᶠ s : L × (K →₀ ℕ), sign s.2 m •
        ∑ i, bXt.repr ((w s.1 s.2).coeff 0) i • vZ t i (l - s.1) (m - s.2)
    let unitColumn (j : K) (l : L) (m : K →₀ ℕ) : Polynomial HY :=
      if l = 0 ∧ m = 0 then Polynomial.C (bXt j) else 0
    let exY (d : effectiveNumericalCurveClasses Xt.structureMap) : L :=
      (((ex.2.1 d).1, 0), (stride : ℤ) * ((r : ℤ) - 1) * (ex.2.1 d).2 2)
    let exX (d : effectiveNumericalCurveClasses X.structureMap) : L := ((d.val, 0), 0)
    let exZ (d : effectiveNumericalCurveClasses cn.1.structureMap) : L :=
      (((ex.2.2 d).1.1, 0), (stride : ℤ) * (ex.2.2 d).2)
    let chZ (t : Fin (r - 1)) (d : effectiveNumericalCurveClasses cn.1.structureMap) : ℂ :=
      Complex.exp (hScalar r t.val * ((ex.2.2 d).2 : ℂ));
    let sRam : ℤ := (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ)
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
    ∃ Nbound : (N₁[X.over] × (Fin 3 → ℤ)) → (K →₀ ℕ) → ℕ,
    (∀ l m q, (τY_slice l m) q ≠ 0 →
      (Odd q ↔ Odd (m.sum fun i e => (e : ℤ) * deg i))) ∧
    (∀ l m q, (τY l m) q ≠ 0 →
      (Odd q ↔ Odd (m.sum fun i e => (e : ℤ) * deg i))) ∧
    (∀ (l : N₁[X.over] × (Fin 3 → ℤ)) (m : K →₀ ℕ) (k : ℤ),
      τY_slice (l, k) m ≠ 0 →
      l ∈ Wdeg ∧ (l, m) ≠ 0 ∧ -((Nbound l m : ℕ) : ℤ) ≤ k ∧ k ≤ ((Nbound l m : ℕ) : ℤ)) := by
  intro K IX IZ p deg uX uZ Xt cn maps target Wdeg eW stride ex S₀W RW coefW sgn L HX HY HZ φX φZ
  intro hXt A B C Aθ Φθ ΨW Tθ Vθ hcols hTθ hAdmθ hAθ hΦinl hΦinr hIsUnit hSubLoop
  intro V0 U0 UW0 hAdm0 hU0 hUW0 point τY τX τZ entry vX vZ hvX hvZ
  intro sign imageX imageZ unitColumn exY exX exZ chZ sRam aExp τY_slice τX_slice τZ_slice
  classical
  let plain : K → ℕ := Sum.elim (fun a => a.1) (fun a => a.1)
  let sliceDegNat : K → ℕ := Sum.elim (fun a => a.1) (fun a => 2 * a.2.1.val + a.1 + 2)
  let sliceDeg : K → ℤ := Sum.elim (fun a => (a.1 : ℤ)) (fun a => (a.1 : ℤ) + 2 * (a.2.1.val : ℤ) + 2)
  have h2Z : (2 : ZMod 2) = 0 := by decide
  have hnegZ : ∀ x : ZMod 2, -x = x := by decide
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hplain_mod2 : ∀ k : K, (plain k : ZMod 2) = p k := fun k => by
    cases k <;> rfl
  have hsliceNat_mod2 : ∀ k : K, (sliceDegNat k : ZMod 2) = p k := fun k => by
    cases k with
    | inl a => rfl
    | inr a =>
      change ((2 * a.2.1.val + a.1 + 2 : ℕ) : ZMod 2) = (a.1 : ZMod 2)
      push_cast; simp [h2Z]
  let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
  have hen := masterEffectiveEnergy_pos_and_finite X.over I r hr codimension _ g ampleW
  have hz2_nat : ∀ n : ℕ, Odd n ↔ (n : ZMod 2) = 1 := fun n => by
    rcases Nat.even_or_odd n with ⟨t, ht⟩ | ⟨t, ht⟩
    · subst ht
      have hne : ¬ Odd (t + t) := by rw [Nat.not_odd_iff_even]; exact ⟨t, rfl⟩
      have hz0 : ((t + t : ℕ) : ZMod 2) = 0 := by rw [← two_mul]; push_cast; simp [h2Z]
      simp [hne, hz0]
    · subst ht
      have ho : Odd (2 * t + 1) := ⟨t, rfl⟩
      have hz1 : ((2 * t + 1 : ℕ) : ZMod 2) = 1 := by push_cast; simp [h2Z]
      simp [ho, hz1]
  have hz2_int : ∀ z : ℤ, Odd z ↔ (z : ZMod 2) = 1 := fun z => by
    rcases Int.even_or_odd z with ⟨t, ht⟩ | ⟨t, ht⟩
    · subst ht
      have hne : ¬ Odd (t + t) := by rw [Int.not_odd_iff_even]; exact ⟨t, rfl⟩
      have hz0 : ((t + t : ℤ) : ZMod 2) = 0 := by rw [← two_mul]; push_cast; simp [h2Z]
      simp [hne, hz0]
    · subst ht
      have ho : Odd (2 * t + 1) := ⟨t, rfl⟩
      have hz1 : ((2 * t + 1 : ℤ) : ZMod 2) = 1 := by push_cast; simp [h2Z]
      simp [ho, hz1]
  have hp_iff : ∀ k : K, Odd (deg k) ↔ p k = 1 := fun k => by
    rw [hz2_int (deg k)]
    have hq : (deg k : ZMod 2) = p k := by cases k <;> rfl
    rw [hq]
  have hodd_m_iff : ∀ (m : K →₀ ℕ) (q : ℕ),
      (TauCeti.oddDegree p m : ZMod 2) = (q : ZMod 2) →
      (Odd q ↔ Odd (m.sum fun i e => (e : ℤ) * deg i)) := by
    intro m q hmq
    have hsum_mod : ((m.sum fun i e => (e : ℤ) * deg i : ℤ) : ZMod 2) =
        (TauCeti.oddDegree p m : ZMod 2) := by
      rw [TauCeti.oddDegree_apply, Finsupp.sum, Finsupp.sum]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      have hdi : (deg i : ZMod 2) = p i := by cases i <;> rfl
      rw [hdi]
      rcases hz2 (p i) with hh | hh <;> simp [hh]
    rw [hz2_nat q, hz2_int, hsum_mod, hmq]
  have hram_repr := (slice_bulk_ramified_repr X I r hr codimension g ampleW h bX bZ hUnitX hUnitZ
    frame P one hOne hP bXt).1
  have hinit := finiteSliceNormalizedSeries_blowup_initial X I r hr codimension g h bX bZ uX uZ N
    frame.basis one frame.degree hOne frame.homogeneous P hP bXt hXt ampleW
  have hhom := finiteSliceNormalizedSeries_homogeneous X I r hr codimension g h bX bZ uX uZ N
    frame.basis one frame.degree hOne frame.homogeneous P hP bXt hXt ampleW
  have hodd_sum_mod2 : ∀ m : K →₀ ℕ,
      ((m.sum (fun α e => (e : ℤ) * (2 - sliceDeg α)) : ℤ) : ZMod 2) =
        (TauCeti.oddDegree p m : ZMod 2) := by
    intro m
    rw [TauCeti.oddDegree_apply, Finsupp.sum, Finsupp.sum]
    push_cast
    refine Finset.sum_congr rfl fun α _ => ?_
    have hsα : (sliceDeg α : ZMod 2) = p α := by
      cases α with
      | inl a => rfl
      | inr a =>
        change (((a.1 : ℤ) + 2 * (a.2.1.val : ℤ) + 2 : ℤ) : ZMod 2) = (a.1 : ZMod 2)
        push_cast; simp [h2Z]
    rw [h2Z, zero_sub, hnegZ, hsα]
    rcases hz2 (p α) with hh | hh <;> simp [hh]
  have hmaps1_par : ∀ (i : K) (d : Wdeg) (m : K →₀ ℕ),
      ((maps.1 i).coeff d).coeff m ≠ 0 → (TauCeti.oddDegree p m : ZMod 2) = p i := by
    intro i d m hne
    have hexk : ∃ k : ℤ, (((maps.1 i).coeff d).coeff m).coeff k ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne (HahnSeries.ext (funext hall))
    obtain ⟨k, hk⟩ := hexk
    have hdeg_i : lat.1.2.2.2 d.val - 2 * k + m.sum (fun α e => (e : ℤ) * (2 - sliceDeg α)) =
        2 - sliceDeg i := by
      by_contra hne'
      exact hk (hhom.1 i d m k hne')
    have hge : Even (lat.1.2.2.2 d.val) :=
      equivariantCurveLattice_degree_even (R := ℂ) (X := X.over) I r hr codimension _ g d.val
    have hgr2 : ((lat.1.2.2.2 d.val : ℤ) : ZMod 2) = 0 := by
      rcases hge with ⟨t, ht⟩; rw [ht, ← two_mul]; push_cast; simp [h2Z]
    have hsi : (sliceDeg i : ZMod 2) = p i := by
      cases i with
      | inl a => rfl
      | inr a =>
        change (((a.1 : ℤ) + 2 * (a.2.1.val : ℤ) + 2 : ℤ) : ZMod 2) = (a.1 : ZMod 2)
        push_cast; simp [h2Z]
    have hcon := congrArg (fun z : ℤ => (z : ZMod 2)) hdeg_i
    rw [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_sub, Int.cast_ofNat,
      hgr2, h2Z, zero_mul, sub_zero, zero_add, hodd_sum_mod2, hsi, zero_sub, hnegZ] at hcon
    exact hcon
  have hτY_slice_supp : ∀ l m, l.1 ∉ Wdeg → τY_slice l m = 0 := fun l m hl => by
    dsimp only [τY_slice]; exact if_neg fun h => hl h.1
  have hτY_supp : ∀ l m, l.1 ∉ Wdeg → τY l m = 0 := fun l m hl => by
    dsimp only [τY]
    exact if_neg fun h0 => hl (by rw [congrArg Prod.fst h0]; exact Wdeg.zero_mem)
  have hτY_slice_par : ∀ l m q, (τY_slice l m) q ≠ 0 →
      (Odd q ↔ Odd (m.sum fun i e => (e : ℤ) * deg i)) := by
    intro ⟨l1, k⟩ m q hne
    have hl1 : l1 ∈ Wdeg := by by_contra h; exact hne (by rw [hτY_slice_supp _ _ h]; rfl)
    have hsum_b : τY_slice (l1, k) m = ∑ i : K, bXt.repr (τY_slice (l1, k) m) i • bXt i :=
      (bXt.sum_repr (τY_slice (l1, k) m)).symm
    rw [hsum_b, DirectSum.sum_apply] at hne
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [DirectSum.smul_apply] at hi
    have hrep_ne : bXt.repr (τY_slice (l1, k) m) i ≠ 0 := left_ne_zero_of_smul hi
    have hbi_ne : (bXt i) q ≠ 0 := right_ne_zero_of_smul hi
    rw [hXt i] at hbi_ne
    have hq_eq : q = sliceDegNat i := by
      by_contra hne'
      exact hbi_ne (finiteSliceKirwanClasses_component X I r hr codimension g h bX bZ uX uZ i q hne')
    have hq_mod : (q : ZMod 2) = p i := by rw [hq_eq]; exact hsliceNat_mod2 i
    rw [← hram_repr i ⟨l1, hl1⟩ m k] at hrep_ne
    have hdiv : (stride : ℤ) ∣ k := by by_contra h; exact hrep_ne (if_neg h)
    rw [if_pos hdiv] at hrep_ne
    have hpar_i : (TauCeti.oddDegree p m : ZMod 2) = p i :=
      hmaps1_par i ⟨l1, hl1⟩ m fun h0 => hrep_ne (by rw [h0, HahnSeries.coeff_zero])
    exact hodd_m_iff m q (hpar_i.trans hq_mod.symm)
  have hτY_par : ∀ l m q, (τY l m) q ≠ 0 →
      (Odd q ↔ Odd (m.sum fun i e => (e : ℤ) * deg i)) := by
    intro l m q hne
    dsimp only [τY] at hne
    have hl0 : l = 0 := by by_contra h; exact hne (by rw [if_neg h]; rfl)
    rw [if_pos hl0, DirectSum.sum_apply] at hne
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hma : m = Finsupp.single a 1 := by by_contra h; exact ha (by rw [if_neg h]; rfl)
    rw [if_pos hma, hXt a] at ha
    have hq_eq : q = sliceDegNat a := by
      by_contra hne'
      exact ha (finiteSliceKirwanClasses_component X I r hr codimension g h bX bZ uX uZ a q hne')
    have hq_mod : (q : ZMod 2) = p a := by rw [hq_eq]; exact hsliceNat_mod2 a
    have hpar_m : (TauCeti.oddDegree p m : ZMod 2) = p a := by
      rw [hma, TauCeti.oddDegree_single]
      rcases hz2 (p a) with hh | hh <;> simp [hh]
    exact hodd_m_iff m q (hpar_m.trans hq_mod.symm)
  have hτY_slice_origin : ∀ k : ℤ, τY_slice ((0 : N₁[X.over] × (Fin 3 → ℤ)), k) 0 = 0 := by
    intro k
    refine bXt.repr.injective (Finsupp.ext fun i => ?_)
    rw [map_zero, Finsupp.zero_apply]
    change bXt.repr (τY_slice ((0 : Wdeg).val, k) 0) i = 0
    rw [← hram_repr i 0 0 k, hinit.1 i]
    simp
  let monoW (l : N₁[X.over] × (Fin 3 → ℤ)) (m : K →₀ ℕ) : ℤ :=
    lat.1.2.2.2 l + m.sum (fun α e => (e : ℤ) * (2 - sliceDeg α))
  let Nbound (l : N₁[X.over] × (Fin 3 → ℤ)) (m : K →₀ ℕ) : ℕ :=
    ∑ j : K, Int.natAbs ((stride : ℤ) * (monoW l m - (2 - sliceDeg j)))
  have hτY_slice_abs : ∀ (l : N₁[X.over] × (Fin 3 → ℤ)) (m : K →₀ ℕ) (k : ℤ),
      τY_slice (l, k) m ≠ 0 →
      l ∈ Wdeg ∧ (l, m) ≠ 0 ∧ -((Nbound l m : ℕ) : ℤ) ≤ k ∧ k ≤ ((Nbound l m : ℕ) : ℤ) := by
    intro l m k hne
    have hl : l ∈ Wdeg := by by_contra h; exact hne (hτY_slice_supp _ _ h)
    have hnz : (l, m) ≠ 0 := by
      intro h0
      have hl0 : l = 0 := congrArg Prod.fst h0
      have hm0 : m = 0 := congrArg Prod.snd h0
      subst hl0; subst hm0
      exact hne (hτY_slice_origin k)
    have hex_i : ∃ i : K, bXt.repr (τY_slice (l, k) m) i ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne (bXt.repr.injective ((Finsupp.ext hall).trans (map_zero _).symm))
    obtain ⟨i, hi⟩ := hex_i
    rw [← hram_repr i ⟨l, hl⟩ m k] at hi
    have hdiv : (stride : ℤ) ∣ k := by by_contra h; exact hi (ite_eq_right h)
    rw [ite_eq_left hdiv] at hi
    have hdeg_eq : lat.1.2.2.2 l - 2 * (k / stride) + m.sum (fun α e => (e : ℤ) * (2 - sliceDeg α)) =
        2 - sliceDeg i := by
      by_contra hne'; exact hi (hhom.1 i ⟨l, hl⟩ m (k / stride) hne')
    have h2k : 2 * k = (stride : ℤ) * (monoW l m - (2 - sliceDeg i)) := by
      have h2j : 2 * (k / stride) = monoW l m - (2 - sliceDeg i) := by dsimp only [monoW]; linarith
      calc 2 * k = 2 * ((stride : ℤ) * (k / stride)) := by rw [Int.mul_ediv_cancel' hdiv]
        _ = (stride : ℤ) * (2 * (k / stride)) := by ring
        _ = (stride : ℤ) * (monoW l m - (2 - sliceDeg i)) := by rw [h2j]
    have hle : Int.natAbs ((stride : ℤ) * (monoW l m - (2 - sliceDeg i))) ≤ Nbound l m := by
      dsimp only [Nbound]
      exact Finset.single_le_sum (f := fun j => Int.natAbs ((stride : ℤ) * (monoW l m - (2 - sliceDeg j)))) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have habs : Int.natAbs (2 * k) ≤ Nbound l m := by rw [h2k]; exact hle
    refine ⟨hl, hnz, ?_, ?_⟩
    · rcases Int.natAbs_eq (2 * k) with h | h <;> omega
    · rcases Int.natAbs_eq (2 * k) with h | h <;> omega
  exact ⟨Nbound,hτY_slice_par,hτY_par,hτY_slice_abs⟩

end HodgeAtoms
