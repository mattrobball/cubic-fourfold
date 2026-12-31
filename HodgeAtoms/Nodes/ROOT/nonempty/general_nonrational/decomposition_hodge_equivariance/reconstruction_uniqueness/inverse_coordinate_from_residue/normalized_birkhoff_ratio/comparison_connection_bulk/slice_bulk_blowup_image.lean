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
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.support
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star.api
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

/-- The signed right convolution of the comparison columns with the unit bulk derivative agrees in both branches with multiplication by its coefficient matrix. -/
@[blueprint "HodgeAtoms.slice_bulk_blowup_image"]
theorem slice_bulk_blowup_image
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
    let vY₀ (j : K) (l : L) (m : K →₀ ℕ) : Polynomial HY :=
      if hl : l.1 ∈ Wdeg then A j ⟨l.1, hl⟩ m l.2 else 0
    let vX₀ (j : K) (l : L) (m : K →₀ ℕ) : Polynomial HX :=
      if hl : l.1 ∈ Wdeg then B j ⟨l.1, hl⟩ m l.2 else 0
    let vZ₀ (t : Fin (r - 1)) (j : K) (l : L) (m : K →₀ ℕ) : Polynomial HZ :=
      if hl : l.1 ∈ Wdeg then C t j ⟨l.1, hl⟩ m l.2 else 0
    let read (M : Matrix K K RW) (i j : K) (q : ℕ) (l : L) (m : K →₀ ℕ) (n : ℕ) : ℂ :=
      if hl : l.1 ∈ Wdeg then sgn m q * coefW (M i j) ⟨l.1, hl⟩ m l.2 n else 0
    let readX (M : Matrix K K RW) j l m n : HX :=
      ∑ i : IX, read M (.inl i) j i.1 l m n • φX i
    let readZ (M : Matrix K K RW) t j l m n : HZ :=
      ∑ i : IZ, read M (.inr ⟨i.1,t,i.2⟩) j i.1 l m n • φZ i
    ∀ (nY : ℕ) (cY : Module.Basis (Fin nY) ℂ HY) (dY : Fin nY → ℕ)
      (BY : HY ≃ₗ[ℂ] Module.Dual ℂ HY)
      (corY : effectiveNumericalCurveClasses Xt.structureMap → ℕ → List HY → Module.Dual ℂ HY),
    OrdinaryFundamentalSolutionInputs Xt BY corY →
    (∀ i j d m, ((ΨW i j).coeff d).coeff m ≠ 0 →
      (TauCeti.oddDegree p m : ZMod 2) = p i + p j) →
    ∀ M_target : K → Matrix K K RW,
    let plain : K → ℕ := Sum.elim (fun a => a.1) (fun a => a.1)
    let wFam (j a : K) := bulkVPrime Xt deg exY (fun _ => 1) cY dY BY corY τY (unitColumn j) a
    let sScal (a i j : K) (l : L) (u : K →₀ ℕ) : Polynomial ℂ :=
      if l.1 ∈ Wdeg then Polynomial.C (bXt.repr ((wFam j a l u).coeff 0) i) else 0
    (∀ a i j d u k z,
        coefW (M_target a i j) d u k z =
          if 0 ≤ z ∧ TauCeti.OddSquarefree p u then
            sgn u (plain i) * (sScal a i j (d.val, k) u).coeff z.toNat
          else 0) →
    ∀ a j l m n,
      let R := ΨW * M_target a
      let w := wFam j a
      (imageX w l m).coeff n = readX R j l m n ∧
      ∀ t, (imageZ t w l m).coeff n = readZ R t j l m n := by
  intro K IX IZ p deg uX uZ Xt cn maps target Wdeg eW stride ex S₀W RW coefW sgn L HX HY HZ φX φZ
  intro hXt A B C Aθ Φθ ΨW Tθ Vθ hcols hTθ hAdmθ hAθ hΦinl hΦinr hIsUnit hSubLoop
  intro V0 U0 UW0 hAdm0 hU0 hUW0 point τY τX τZ entry vX vZ hvX hvZ
  intro sign imageX imageZ unitColumn exY exX exZ chZ sRam aExp τY_slice τX_slice τZ_slice
  intro vY₀ vX₀ vZ₀ read readX readZ nY cY dY BY corY hInY hΨW_par M_target plain wFam sScal hM_target_sScal
  classical
  have hLaurentOne (z : ℤ) : (1 : LaurentPolynomial ℂ).coeff z = if z = 0 then 1 else 0 := by
    exact LaurentPolynomial.coeff_one z
  have hplain_mod2 : ∀ k : K, (plain k : ZMod 2) = p k := fun k => by
    cases k <;> rfl
  have hsgn_sq : ∀ (m : K →₀ ℕ) (q : ℕ), sgn m q * sgn m q = 1 := fun m q => by
    dsimp only [sgn]
    rw [← pow_add, ← two_mul, pow_mul (-1 : ℂ) 2, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow]
  have hen := masterEffectiveEnergy_pos_and_finite X.over I r hr codimension _ g ampleW
  have h2Z : (2 : ZMod 2) = 0 := by decide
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
  have hfibs := slice_bulk_exponent_fibers X I r hr codimension g
  have hexY_mem : ∀ dd, (exY dd).1 ∈ Wdeg := hfibs.2.2.1
  -- Vanishing of `(wFam j a l u).coeff 0` outside `Wdeg`.
  have hw_supp : ∀ a j l u, l.1 ∉ Wdeg → (wFam j a l u).coeff 0 = 0 := by
    intro a j l u hl
    dsimp only [wFam]
    by_cases hrep : ∃ k, Odd (deg k) ∧ 1 < u k
    · rw [bulkVPrime_of_repeated Xt deg exY (fun _ => 1) cY dY BY corY τY (unitColumn j) a l u hrep,
        Polynomial.coeff_zero]
    · rw [bulkVPrime_of_not_repeated Xt deg exY (fun _ => 1) cY dY BY corY τY (unitColumn j) a l u hrep,
        Polynomial.coeff_add, bulkDerivV1_coeff_zero, zero_add]
      have hstar0 : bulkStarTauV Xt deg exY (fun _ => 1) cY dY BY corY τY (unitColumn j) a l u = 0 := by
        let U : AddSubmonoid (L × (K →₀ ℕ)) := (Wdeg.prod ⊤).prod ⊤
        have ht : ∀ b m, (b,m) ∉ U → τY b m = 0 := by
          intro b m hb
          dsimp only [τY]
          exact ite_eq_right fun h => hb ⟨⟨by rw [h]; exact Wdeg.zero_mem,trivial⟩,trivial⟩
        have hv : ∀ b m, (b,m) ∉ U → unitColumn j b m = 0 := by
          intro b m hb
          dsimp only [unitColumn]
          exact ite_eq_right fun h => hb ⟨⟨by rw [h.1]; exact Wdeg.zero_mem,trivial⟩,trivial⟩
        have ht0 : τY 0 0 = 0 := by
          dsimp only [τY]
          rw [ite_eq_left rfl]
          refine Finset.sum_eq_zero fun b _ => ite_eq_right ?_
          intro he
          have hd := congrArg (Finsupp.degree : (K →₀ ℕ) →+ ℕ) he
          simp at hd
        rw [bulkStarTauV_def]
        refine finsum_eq_zero_of_forall_eq_zero fun s => ?_
        by_contra hn
        obtain ⟨_,_,_,_,_,_,_,hm⟩ := bulkStarTauV_term_factors Xt deg exY (fun _ => 1) cY dY BY corY
          hInY τY (unitColumn j) U (fun d => ⟨⟨hexY_mem d,trivial⟩,trivial⟩) ht hv ht0 a l u s hn
        exact hl hm.1.1
      rw [hstar0, Polynomial.coeff_zero]
  -- Regularity of `ΨW` via `loopComparison_nonneg` and `blowupOrigin`.
  have hΨW_nonneg : ∀ i j d m k (z : ℤ), z < 0 → coefW (ΨW i j) d m k z = 0 := by
    have hborig := IritaniFiniteSliceComparisonColumns.blowupOrigin X I r hr codimension g ampleW h
      bX bZ hUnitX hUnitZ frame one hOne P A B C hcols
    have hA_orig : Aθ.map (fun a : RW => TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p (AlgHom.id A∞ A∞) ((a.coeff 0).coeff 0))) = (1 : Matrix K K RW) := by
      ext i j : 1
      rw [Matrix.map_apply, Matrix.one_apply]
      have h00 : ((Aθ i j).coeff 0).coeff 0 = if i = j then (1 : A∞) else 0 := by
        ext k z
        have hcoef := hAθ i j 0 0 k z
        dsimp only [coefW] at hcoef
        rw [hcoef, hborig j k]
        split_ifs with hz hk hij
        · subst hk
          have hzn : z.toNat = 0 → z = 0 := by omega
          by_cases hz0 : z = 0
          · subst hz0; subst hij
            rw [Int.toNat_zero, Polynomial.coeff_C_zero, ← hXt i, Module.Basis.repr_self,
              Finsupp.single_eq_same, HahnSeries.coeff_one, if_pos rfl,
              hLaurentOne, if_pos rfl]
            dsimp only [sgn]; simp
          · have hzn' : z.toNat ≠ 0 := by omega
            rw [Polynomial.coeff_C, if_neg hzn', map_zero, Finsupp.zero_apply, mul_zero,
              HahnSeries.coeff_one, if_pos rfl, hLaurentOne, if_neg hz0]
        · subst hk
          by_cases hz0 : z = 0
          · subst hz0
            rw [Int.toNat_zero, Polynomial.coeff_C_zero, ← hXt j, Module.Basis.repr_self,
              Finsupp.single_eq_of_ne hij, mul_zero]; rfl
          · have hzn' : z.toNat ≠ 0 := by omega
            rw [Polynomial.coeff_C, if_neg hzn', map_zero, Finsupp.zero_apply, mul_zero]; rfl
        · rw [Polynomial.coeff_zero, map_zero, Finsupp.zero_apply, mul_zero,
            HahnSeries.coeff_one, if_neg hk]; rfl
        · rw [Polynomial.coeff_zero, map_zero, Finsupp.zero_apply, mul_zero]; rfl
        · rw [HahnSeries.coeff_one]
          by_cases hk0 : k = 0
          · rw [if_pos hk0, hLaurentOne, if_neg (by omega)]
          · rw [if_neg hk0]; rfl
        · rfl
      rw [h00]
      split_ifs with hij
      · rw [map_one]; rfl
      · rw [map_zero, TauCeti.NovikovSeries.single_zero]
    have hposA : ∀ i j d m k (z : ℤ), z < 0 → coefW (Aθ i j) d m k z = 0 := fun i j d m k z hz => by
      rw [hAθ i j d m k z, if_neg (not_le.mpr hz)]
    have hposΦ : ∀ i j d m k (z : ℤ), z < 0 → coefW (Φθ i j) d m k z = 0 := fun i j d m k z hz => by
      cases i with
      | inl iX => rw [hΦinl iX j d m k z, if_neg (not_le.mpr hz)]
      | inr iZ => rw [hΦinr iZ.2.1 ⟨iZ.1, iZ.2.2⟩ j d m k z, if_neg (not_le.mpr hz)]
    have hreg := loopComparison_nonneg p eW hen.1 hen.2 Vθ Aθ Φθ ΨW
    have hdecK : (fun a b : K => LinearOrder.toDecidableEq a b) = (inferInstance : DecidableEq K) :=
      Subsingleton.elim _ _
    rw [hdecK] at hreg
    exact hreg hIsUnit hA_orig hposA hposΦ hSubLoop
  -- Build bases for `HX` and `HZ` and apply `rightConv_eq_matrix_mul` on both.
  obtain ⟨BX_basis, hBX_apply, hBX_repr⟩ := exists_directSum_basis bX
  let eIX : IX ≃ Fin (Fintype.card IX) := Fintype.equivFin IX
  let bX_fin : Module.Basis (Fin (Fintype.card IX)) ℂ HX := BX_basis.reindex eIX
  let degX_fin : Fin (Fintype.card IX) → ℕ := fun o => (eIX.symm o).1
  have hbX_fin_repr : ∀ (y : HX) (o : Fin (Fintype.card IX)),
      bX_fin.repr y o = (bX (eIX.symm o).1).repr (y (eIX.symm o).1) (eIX.symm o).2 := fun y o => by
    rw [BX_basis.repr_reindex_apply y eIX o]
    exact hBX_repr y (eIX.symm o)
  have hvX_supp : ∀ j l m, l.1 ∉ Wdeg → vX j l m = 0 := fun j l m hl =>
    Polynomial.ext fun n => by
      rw [hvX j l m n, Polynomial.coeff_zero]
      refine Finset.sum_eq_zero fun i _ => ?_
      dsimp only [entry]; rw [dif_neg hl, zero_smul]
  let V_mat_X : Matrix (Fin (Fintype.card IX)) K RW := fun o j => ΨW (.inl (eIX.symm o)) j
  have hV_mat_X_coef : ∀ (o : Fin (Fintype.card IX)) (j : K) (d : Wdeg) (ν : K →₀ ℕ) (k z : ℤ),
      coefW (V_mat_X o j) d ν k z =
        if 0 ≤ z ∧ TauCeti.OddSquarefree p ν then
          sgn ν (degX_fin o) * bX_fin.repr ((vX j (d.val, k) ν).coeff z.toNat) o
        else 0 := by
    intro o j d ν k z
    by_cases hcond : 0 ≤ z ∧ TauCeti.OddSquarefree p ν
    · rw [if_pos hcond, hvX j (d.val, k) ν z.toNat, map_sum, Finsupp.finsetSum_apply]
      have hterm : ∀ i : IX, bX_fin.repr (entry (.inl i) j i.1 (d.val, k) ν z.toNat • φX i) o =
          if i = eIX.symm o then entry (.inl i) j i.1 (d.val, k) ν z.toNat else 0 := by
        intro i
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, show φX i = bX_fin (eIX i) by
          dsimp only [bX_fin]
          rw [Module.Basis.reindex_apply]
          change DirectSum.of _ i.1 (bX i.1 i.2) = BX_basis (eIX.symm (eIX i))
          rw [eIX.symm_apply_apply, hBX_apply i],
          Module.Basis.repr_self, Finsupp.single_apply]
        by_cases hi : i = eIX.symm o
        · rw [if_pos hi, if_pos (by rw [hi, eIX.apply_symm_apply]), mul_one]
        · rw [if_neg hi, if_neg (fun h => hi (by rw [← h, eIX.symm_apply_apply])), mul_zero]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq' Finset.univ (eIX.symm o), if_pos (Finset.mem_univ _)]
      dsimp only [entry, degX_fin, V_mat_X]
      rw [dif_pos d.property, ← mul_assoc, hsgn_sq ν (eIX.symm o).1, one_mul, Int.toNat_of_nonneg hcond.1]
    · rw [if_neg hcond]
      by_cases hz : 0 ≤ z
      · have hsq : ¬ TauCeti.OddSquarefree p ν := fun h => hcond ⟨hz, h⟩
        have hc0 := ((V_mat_X o j).coeff d).coeff_eq_zero_of_not_oddSquarefree hsq
        change ((((V_mat_X o j).coeff d).coeff ν).coeff k).coeff z = 0
        rw [hc0, HahnSeries.coeff_zero]; rfl
      · exact hΨW_nonneg (.inl (eIX.symm o)) j d ν k z (lt_of_not_ge hz)
  have hV_mat_X_hom : ∀ (o : Fin (Fintype.card IX)) (j : K) (d : Wdeg) (ν : K →₀ ℕ),
      ((V_mat_X o j).coeff d).coeff ν ≠ 0 →
        (TauCeti.oddDegree p ν : ZMod 2) = (degX_fin o : ZMod 2) + p j :=
    fun o j d ν hne => hΨW_par (.inl (eIX.symm o)) j d ν hne
  obtain ⟨BZ_basis, hBZ_apply, hBZ_repr⟩ := exists_center_basis X I r hr codimension bZ
  let eIZ : IZ ≃ Fin (Fintype.card IZ) := Fintype.equivFin IZ
  let bZ_fin : Module.Basis (Fin (Fintype.card IZ)) ℂ HZ := BZ_basis.reindex eIZ
  let degZ_fin : Fin (Fintype.card IZ) → ℕ := fun o => (eIZ.symm o).1
  have hvZ_supp : ∀ t j l m, l.1 ∉ Wdeg → vZ t j l m = 0 := fun t j l m hl =>
    Polynomial.ext fun n => by
      rw [hvZ t j l m n, Polynomial.coeff_zero]
      refine Finset.sum_eq_zero fun i _ => ?_
      dsimp only [entry]; rw [dif_neg hl, zero_smul]
  let V_mat_Z (t : Fin (r - 1)) : Matrix (Fin (Fintype.card IZ)) K RW :=
    fun o j => ΨW (.inr ⟨(eIZ.symm o).1, t, (eIZ.symm o).2⟩) j
  have hV_mat_Z_coef : ∀ (t : Fin (r - 1)) (o : Fin (Fintype.card IZ)) (j : K) (d : Wdeg) (ν : K →₀ ℕ) (k z : ℤ),
      coefW (V_mat_Z t o j) d ν k z =
        if 0 ≤ z ∧ TauCeti.OddSquarefree p ν then
          sgn ν (degZ_fin o) * bZ_fin.repr ((vZ t j (d.val, k) ν).coeff z.toNat) o
        else 0 := by
    intro t o j d ν k z
    by_cases hcond : 0 ≤ z ∧ TauCeti.OddSquarefree p ν
    · rw [if_pos hcond, hvZ t j (d.val, k) ν z.toNat, map_sum, Finsupp.finsetSum_apply]
      have hterm : ∀ i : IZ, bZ_fin.repr (entry (.inr ⟨i.1, t, i.2⟩) j i.1 (d.val, k) ν z.toNat • φZ i) o =
          if i = eIZ.symm o then entry (.inr ⟨i.1, t, i.2⟩) j i.1 (d.val, k) ν z.toNat else 0 := by
        intro i
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, show φZ i = bZ_fin (eIZ i) by
          dsimp only [bZ_fin]
          rw [Module.Basis.reindex_apply]
          change ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
            (DirectSum.of _ i.1 (bZ i.1 i.2)) = BZ_basis (eIZ.symm (eIZ i))
          rw [eIZ.symm_apply_apply, hBZ_apply i],
          Module.Basis.repr_self, Finsupp.single_apply]
        by_cases hi : i = eIZ.symm o
        · rw [if_pos hi, if_pos (by rw [hi, eIZ.apply_symm_apply]), mul_one]
        · rw [if_neg hi, if_neg (fun h => hi (by rw [← h, eIZ.symm_apply_apply])), mul_zero]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq' Finset.univ (eIZ.symm o), if_pos (Finset.mem_univ _)]
      dsimp only [entry, degZ_fin, V_mat_Z]
      rw [dif_pos d.property, ← mul_assoc, hsgn_sq ν (eIZ.symm o).1, one_mul, Int.toNat_of_nonneg hcond.1]
    · rw [if_neg hcond]
      by_cases hz : 0 ≤ z
      · have hsq : ¬ TauCeti.OddSquarefree p ν := fun h => hcond ⟨hz, h⟩
        have hc0 := ((V_mat_Z t o j).coeff d).coeff_eq_zero_of_not_oddSquarefree hsq
        change ((((V_mat_Z t o j).coeff d).coeff ν).coeff k).coeff z = 0
        rw [hc0, HahnSeries.coeff_zero]; rfl
      · exact hΨW_nonneg (.inr ⟨(eIZ.symm o).1, t, (eIZ.symm o).2⟩) j d ν k z (lt_of_not_ge hz)
  have hV_mat_Z_hom : ∀ (t : Fin (r - 1)) (o : Fin (Fintype.card IZ)) (j : K) (d : Wdeg) (ν : K →₀ ℕ),
      ((V_mat_Z t o j).coeff d).coeff ν ≠ 0 →
        (TauCeti.oddDegree p ν : ZMod 2) = (degZ_fin o : ZMod 2) + p j :=
    fun t o j d ν hne => hΨW_par (.inr ⟨(eIZ.symm o).1, t, (eIZ.symm o).2⟩) j d ν hne
  -- Finite support helper for the convolution in `imageX` and `imageZ`.
  intro a j l m n
  dsimp only
  have hRightX := (rightConv_eq_matrix_mul X Wdeg eW hen.1 hen.2 p deg plain hp_iff hplain_mod2
    bX_fin degX_fin vX hvX_supp V_mat_X hV_mat_X_coef hV_mat_X_hom
    (sScal a) (fun i j l m hl => by dsimp only [sScal]; exact ite_eq_right hl)
    (M_target a) (hM_target_sScal a)).2
  have hRightZ := fun t : Fin (r - 1) =>
    (rightConv_eq_matrix_mul cn.1 Wdeg eW hen.1 hen.2 p deg plain hp_iff hplain_mod2
      bZ_fin degZ_fin (vZ t) (hvZ_supp t) (V_mat_Z t) (hV_mat_Z_coef t) (hV_mat_Z_hom t)
      (sScal a) (fun i j l m hl => by dsimp only [sScal]; exact ite_eq_right hl)
      (M_target a) (hM_target_sScal a)).2
  have hvX_low : ∀ iK (d' : Wdeg) (u' : K →₀ ℕ), ∃ lo : ℤ, ∀ k' < lo, vX iK (d'.val, k') u' = 0 := by
    intro iK d' u'
    choose lo hlo using fun i : IX => laurentSeries_coeff_low (((ΨW (.inl i) iK).coeff d').coeff u')
    let loMin : ℤ := if hne : (Finset.univ : Finset IX).Nonempty then Finset.univ.inf' hne lo else 0
    refine ⟨loMin, fun k' hk' => Polynomial.ext fun n' => ?_⟩
    rw [hvX iK (d'.val, k') u' n', Polynomial.coeff_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hneI : (Finset.univ : Finset IX).Nonempty := ⟨i, Finset.mem_univ i⟩
    have hkli : k' < lo i := lt_of_lt_of_le hk' (by dsimp only [loMin]; rw [dif_pos hneI]; exact Finset.inf'_le lo (Finset.mem_univ i))
    dsimp only [entry, coefW]
    rw [dif_pos d'.property, hlo i k' hkli]; simp
  have hvZ_low : ∀ (t : Fin (r - 1)) iK (d' : Wdeg) (u' : K →₀ ℕ), ∃ lo : ℤ, ∀ k' < lo, vZ t iK (d'.val, k') u' = 0 := by
    intro t iK d' u'
    choose lo hlo using fun i : IZ => laurentSeries_coeff_low (((ΨW (.inr ⟨i.1, t, i.2⟩) iK).coeff d').coeff u')
    let loMin : ℤ := if hne : (Finset.univ : Finset IZ).Nonempty then Finset.univ.inf' hne lo else 0
    refine ⟨loMin, fun k' hk' => Polynomial.ext fun n' => ?_⟩
    rw [hvZ t iK (d'.val, k') u' n', Polynomial.coeff_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hneI : (Finset.univ : Finset IZ).Nonempty := ⟨i, Finset.mem_univ i⟩
    have hkli : k' < lo i := lt_of_lt_of_le hk' (by dsimp only [loMin]; rw [dif_pos hneI]; exact Finset.inf'_le lo (Finset.mem_univ i))
    dsimp only [entry, coefW]
    rw [dif_pos d'.property, hlo i k' hkli]; simp
  have hwCoeff_rep : ∀ iK l' u', ¬ TauCeti.OddSquarefree p u' →
      bXt.repr ((wFam j a l' u').coeff 0) iK = 0 := by
    intro iK l' u' hsq
    have hrep : ∃ r0, Odd (deg r0) ∧ 1 < u' r0 := by
      rw [TauCeti.oddSquarefree_iff] at hsq; push Not at hsq
      obtain ⟨r0, hr0, hlt1⟩ := hsq
      exact ⟨r0, (hp_iff r0).mpr hr0, hlt1⟩
    dsimp only [wFam]
    rw [bulkVPrime_of_repeated Xt deg exY (fun _ => 1) cY dY BY corY τY (unitColumn j) a l' u' hrep,
      Polynomial.coeff_zero, map_zero, Finsupp.zero_apply]
  have hM_col_w : ∀ iK (d : Wdeg) (u : K →₀ ℕ) (k : ℤ), TauCeti.OddSquarefree p u →
      ((((M_target a iK j).coeff d).coeff u).coeff k).coeff 0 =
        (-1 : ℂ) ^ (TauCeti.oddDegree p u * plain iK) * bXt.repr ((wFam j a (d.val, k) u).coeff 0) iK := by
    intro iK d u k hsqu
    have h := hM_target_sScal a iK j d u k 0
    rw [ite_eq_left ⟨le_refl 0, hsqu⟩] at h
    dsimp only [sScal] at h
    rw [ite_eq_left d.property, Int.toNat_zero, Polynomial.coeff_C_zero] at h
    exact h
  constructor
  · skip
    exact slice_bulk_rightConv_finsum_eq Wdeg eW hen.1 hen.2 p deg plain hp_iff
      eIX bX_fin φX
      (fun i => by dsimp only [bX_fin]; rw [Module.Basis.reindex_apply]; change BX_basis (eIX.symm (eIX i)) = φX i; rw [eIX.symm_apply_apply, hBX_apply i])
      (fun i => i.1) (fun iK l' u' => bXt.repr ((wFam j a l' u').coeff 0) iK)
      (fun iK l' u' hl' => by rw [hw_supp a j l' u' hl', map_zero, Finsupp.zero_apply])
      hwCoeff_rep (fun iK => M_target a iK j) hM_col_w
      vX hvX_supp hvX_low (fun i => (ΨW * M_target a) (.inl i) j) l m n
      (fun o d k => by
        have hmul : (ΨW * M_target a) (.inl (eIX.symm o)) j = (V_mat_X * M_target a) o j := rfl
        rw [hmul]; exact hRightX o j d m k n)
  · intro t
    skip
    exact slice_bulk_rightConv_finsum_eq Wdeg eW hen.1 hen.2 p deg plain hp_iff
      eIZ bZ_fin φZ
      (fun i => by dsimp only [bZ_fin]; rw [Module.Basis.reindex_apply]; change BZ_basis (eIZ.symm (eIZ i)) = φZ i; rw [eIZ.symm_apply_apply, hBZ_apply i])
      (fun i => i.1) (fun iK l' u' => bXt.repr ((wFam j a l' u').coeff 0) iK)
      (fun iK l' u' hl' => by rw [hw_supp a j l' u' hl', map_zero, Finsupp.zero_apply])
      hwCoeff_rep (fun iK => M_target a iK j) hM_col_w
      (vZ t) (hvZ_supp t) (hvZ_low t) (fun i => (ΨW * M_target a) (.inr ⟨i.1, t, i.2⟩) j) l m n
      (fun o d k => by
        have hmul : (ΨW * M_target a) (.inr ⟨(eIZ.symm o).1, t, (eIZ.symm o).2⟩) j = (V_mat_Z t * M_target a) o j := rfl
        rw [hmul]; exact hRightZ t o j d m k n)

end HodgeAtoms
