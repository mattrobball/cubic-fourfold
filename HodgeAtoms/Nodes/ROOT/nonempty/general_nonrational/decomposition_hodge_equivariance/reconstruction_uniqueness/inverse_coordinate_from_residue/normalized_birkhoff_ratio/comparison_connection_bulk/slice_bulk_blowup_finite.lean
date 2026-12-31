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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.slice_bulk_chamber_column_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.slice_bulk_energy_list_finite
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

/-- Both the slice and the target have finite lists for the differentiated quantum product, including when the lists carry the original column or the constant basis column. -/
@[blueprint "HodgeAtoms.slice_bulk_blowup_finite"]
theorem slice_bulk_blowup_finite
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
    ∀ (Nbound : (N₁[X.over] × (Fin 3 → ℤ)) → (K →₀ ℕ) → ℕ),
    (∀ (l : N₁[X.over] × (Fin 3 → ℤ)) (m : K →₀ ℕ) (k : ℤ),
      τY_slice (l, k) m ≠ 0 →
      l ∈ Wdeg ∧ (l, m) ≠ 0 ∧ -((Nbound l m : ℕ) : ℤ) ≤ k ∧ k ≤ ((Nbound l m : ℕ) : ℤ)) →
    (∀ a l m, {s : effectiveNumericalCurveClasses Xt.structureMap × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
      (exY s.1, 0) + s.2.1 + s.2.2.sum = (l, m) ∧
      τY_slice s.2.1.1 (s.2.1.2 + Finsupp.single a 1) ≠ 0 ∧
      ∀ y ∈ s.2.2, τY_slice y.1 y.2 ≠ 0}.Finite) ∧
    (∀ a l m, {s : effectiveNumericalCurveClasses Xt.structureMap × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
      (exY s.1, 0) + s.2.1 + s.2.2.sum = (l, m) ∧
      τY s.2.1.1 (s.2.1.2 + Finsupp.single a 1) ≠ 0 ∧
      ∀ y ∈ s.2.2, τY y.1 y.2 ≠ 0}.Finite) ∧
    (∀ a j l m,
      {s : effectiveNumericalCurveClasses Xt.structureMap × (L × (K →₀ ℕ)) ×
          (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
        (exY s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.sum = (l, m) ∧
        vY₀ j s.2.1.1 s.2.1.2 ≠ 0 ∧
        τY_slice s.2.2.1.1 (s.2.2.1.2 + Finsupp.single a 1) ≠ 0 ∧
        ∀ y ∈ s.2.2.2, τY_slice y.1 y.2 ≠ 0}.Finite) ∧
    (∀ a j l m,
      {s : effectiveNumericalCurveClasses Xt.structureMap × (L × (K →₀ ℕ)) ×
          (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
        (exY s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.sum = (l, m) ∧
        unitColumn j s.2.1.1 s.2.1.2 ≠ 0 ∧
        τY s.2.2.1.1 (s.2.2.1.2 + Finsupp.single a 1) ≠ 0 ∧
        ∀ y ∈ s.2.2.2, τY y.1 y.2 ≠ 0}.Finite) := by
  intro K IX IZ p deg uX uZ Xt cn maps target Wdeg eW stride ex S₀W RW coefW sgn L HX HY HZ φX φZ
  intro hXt A B C Aθ Φθ ΨW Tθ Vθ hcols hTθ hAdmθ hAθ hΦinl hΦinr hIsUnit hSubLoop
  intro V0 U0 UW0 hAdm0 hU0 hUW0 point τY τX τZ entry vX vZ hvX hvZ
  intro sign imageX imageZ unitColumn exY exX exZ chZ sRam aExp τY_slice τX_slice τZ_slice
  intro vY₀ Nbound hτY_slice_abs
  classical
  have hA_k_fin := slice_bulk_chamber_column_finite X I r hr codimension g ampleX ampleW h bX bZ hUnitX hUnitZ frame P one hOne hP bXt hXt A B C Aθ Φθ ΨW Tθ Vθ hcols hTθ hAdmθ hAθ
  obtain ⟨ρ, hρnn, hρpos, hρfin⟩ := slice_bulk_positive_energy X I r hr codimension g ampleW K
  have hfibs := slice_bulk_exponent_fibers X I r hr codimension g
  have hexY_mem : ∀ dd, (exY dd).1 ∈ Wdeg := hfibs.2.2.1
  have hexY_fib : ∀ x : L, {dd : effectiveNumericalCurveClasses Xt.structureMap | exY dd = x}.Finite :=
    hfibs.2.2.2.2.2
  have hlistFin_gen : ∀ (Sfin : Finset (L × (K →₀ ℕ))) (len : ℕ),
      {ys : List (L × (K →₀ ℕ)) | ys.length ≤ len ∧ ∀ y ∈ ys, y ∈ Sfin}.Finite := by
    intro Sfin len
    induction len with
    | zero =>
      refine (Set.finite_singleton ([] : List (L × (K →₀ ℕ)))).subset fun ys hys => ?_
      exact Set.mem_singleton_iff.mpr (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hys.1))
    | succ len ih =>
      refine (Set.finite_singleton ([] : List (L × (K →₀ ℕ))) |>.union
        (((Sfin.finite_toSet).prod ih).image fun p => p.1 :: p.2)).subset fun ys hys => ?_
      cases ys with
      | nil => exact Or.inl rfl
      | cons y ys =>
        exact Or.inr ⟨(y, ys), ⟨hys.2 y (List.mem_cons_self ..),
          ⟨Nat.le_of_succ_le_succ hys.1, fun z hz => hys.2 z (List.mem_cons_of_mem y hz)⟩⟩, rfl⟩
  have hfin_MY_slice : ∀ a l m, {s : effectiveNumericalCurveClasses Xt.structureMap × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
      (exY s.1, 0) + s.2.1 + s.2.2.sum = (l, m) ∧
      τY_slice s.2.1.1 (s.2.1.2 + Finsupp.single a 1) ≠ 0 ∧
      ∀ y ∈ s.2.2, τY_slice y.1 y.2 ≠ 0}.Finite := by
    intro a l m
    have hτ_k_fin : ∀ (d : Wdeg) (u : K →₀ ℕ), {k : ℤ | τY_slice (d.val, k) u ≠ 0}.Finite :=
      fun d u => (Finset.Icc (-((Nbound d.val u : ℕ) : ℤ)) ((Nbound d.val u : ℕ) : ℤ)).finite_toSet.subset
        fun k hk => Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨(hτY_slice_abs d.val u k hk).2.2.1, (hτY_slice_abs d.val u k hk).2.2.2⟩)
    have hbase := slice_bulk_energy_list_finite Wdeg ρ hρnn hρpos hρfin exY hexY_mem hexY_fib Nbound
      (fun l' m' => τY_slice l' m' ≠ 0) (fun l' m' => τY_slice l' m' ≠ 0)
      (fun l' m' hne => (hτY_slice_abs l'.1 m' l'.2 hne).1) hτ_k_fin hτY_slice_abs l (m + Finsupp.single a 1)
    let fShift : effectiveNumericalCurveClasses Xt.structureMap × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) →
        effectiveNumericalCurveClasses Xt.structureMap × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) :=
      fun s => (s.1, (s.2.1.1, s.2.1.2 + Finsupp.single a 1), s.2.2)
    refine Set.Finite.of_finite_image (f := fShift) (hbase.subset ?_) ?_
    · rintro _ ⟨⟨dd, ⟨φ1, φ2⟩, Λ₁⟩, ⟨hsum, hφ, hΛ⟩, rfl⟩
      refine ⟨hφ, hΛ, ?_⟩
      change (exY dd, (0 : K →₀ ℕ)) + (φ1, φ2 + Finsupp.single a 1) + Λ₁.sum = (l, m + Finsupp.single a 1)
      have h1 := congrArg Prod.fst hsum
      have h2 := congrArg Prod.snd hsum
      refine Prod.ext h1 ?_
      change (0 : K →₀ ℕ) + (φ2 + Finsupp.single a 1) + Λ₁.sum.2 = m + Finsupp.single a 1
      change (0 : K →₀ ℕ) + φ2 + Λ₁.sum.2 = m at h2
      rw [← h2]; abel
    · rintro ⟨dd, ⟨φ1, φ2⟩, Λ₁⟩ _ ⟨dd', ⟨φ1', φ2'⟩, Λ₁'⟩ _ he
      obtain ⟨rfl, htail⟩ := Prod.mk.inj he
      obtain ⟨hφ, rfl⟩ := Prod.mk.inj htail
      obtain ⟨rfl, hφ2⟩ := Prod.mk.inj hφ
      exact Prod.ext rfl (Prod.ext (Prod.ext rfl (add_right_cancel hφ2)) rfl)
  -- Direct finiteness for `τY` (only `l = 0` and singletons `Finsupp.single b 1` are nonzero).
  let τY_fin : Finset (L × (K →₀ ℕ)) := Finset.univ.image fun b : K => ((0 : L), Finsupp.single b 1)
  have hτY_mem_fin : ∀ y : L × (K →₀ ℕ), τY y.1 y.2 ≠ 0 → y ∈ τY_fin := by
    intro y hy
    dsimp only [τY] at hy
    have hy1 : y.1 = 0 := by by_contra h; exact hy (if_neg h)
    rw [if_pos hy1] at hy
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    have hy2 : y.2 = Finsupp.single b 1 := by by_contra h; exact hb (if_neg h)
    exact Finset.mem_image.mpr ⟨b, Finset.mem_univ b, Prod.ext hy1.symm hy2.symm⟩
  have hτY_list_deg : ∀ ys : List (L × (K →₀ ℕ)), (∀ y ∈ ys, y ∈ τY_fin) →
      ys.sum.1 = 0 ∧ ys.length = Finsupp.degree ys.sum.2 := by
    intro ys
    induction ys with
    | nil => intro _; simp
    | cons y ys ih =>
      intro hall
      obtain ⟨b, -, hb⟩ := Finset.mem_image.mp (hall y (List.mem_cons_self ..))
      have ih' := ih fun z hz => hall z (List.mem_cons_of_mem y hz)
      have hy1 : y.1 = 0 := (congrArg Prod.fst hb).symm
      have hy2 : y.2 = Finsupp.single b 1 := (congrArg Prod.snd hb).symm
      simp only [List.sum_cons, Prod.fst_add, Prod.snd_add, hy1, zero_add, ih'.1, true_and,
        List.length_cons, hy2, map_add, Finsupp.degree_single]
      omega
  have hfin_MY_target : ∀ a l m, {s : effectiveNumericalCurveClasses Xt.structureMap × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
      (exY s.1, 0) + s.2.1 + s.2.2.sum = (l, m) ∧
      τY s.2.1.1 (s.2.1.2 + Finsupp.single a 1) ≠ 0 ∧
      ∀ y ∈ s.2.2, τY y.1 y.2 ≠ 0}.Finite := by
    intro a l m
    refine (((hexY_fib l).prod (Set.finite_singleton ((0 : L), (0 : K →₀ ℕ)))).prod
      (hlistFin_gen τY_fin (Finsupp.degree m))).image (fun p => (p.1.1, p.1.2, p.2)) |>.subset ?_
    rintro ⟨dd, φ, Λ₁⟩ ⟨hsum, hφ, hΛ⟩
    have hφ_in := hτY_mem_fin (φ.1, φ.2 + Finsupp.single a 1) hφ
    obtain ⟨b, -, hb⟩ := Finset.mem_image.mp hφ_in
    have hφ1 : φ.1 = 0 := (congrArg Prod.fst hb).symm
    have hφ2 : φ.2 = 0 := by
      have hdeg := congrArg (Finsupp.degree : (K →₀ ℕ) →+ ℕ) (congrArg Prod.snd hb).symm
      simp only [map_add, Finsupp.degree_single] at hdeg
      exact (Finsupp.degree_eq_zero_iff φ.2).mp (by omega)
    have hΛ_in : ∀ y ∈ Λ₁, y ∈ τY_fin := fun y hy => hτY_mem_fin y (hΛ y hy)
    have hΛ_prop := hτY_list_deg Λ₁ hΛ_in
    have hdd_eq : exY dd = l := by
      have h1 := congrArg Prod.fst hsum
      change exY dd + φ.1 + Λ₁.sum.1 = l at h1
      rw [hφ1, hΛ_prop.1, add_zero, add_zero] at h1; exact h1
    have hlen : Λ₁.length ≤ Finsupp.degree m := by
      have h2 := congrArg Prod.snd hsum
      change (0 : K →₀ ℕ) + φ.2 + Λ₁.sum.2 = m at h2
      rw [zero_add, hφ2, zero_add] at h2
      rw [hΛ_prop.2, h2]
    exact ⟨((dd, φ), Λ₁), ⟨⟨hdd_eq, Prod.ext hφ1 hφ2⟩, ⟨hlen, hΛ_in⟩⟩, rfl⟩
  -- `hfin_v` for `vY₀` and `unitColumn` using `finite_bulk_derivative_terms`.
  have hfin_vY₀ : ∀ a j l m,
      {s : effectiveNumericalCurveClasses Xt.structureMap × (L × (K →₀ ℕ)) ×
          (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
        (exY s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.sum = (l, m) ∧
        vY₀ j s.2.1.1 s.2.1.2 ≠ 0 ∧
        τY_slice s.2.2.1.1 (s.2.2.1.2 + Finsupp.single a 1) ≠ 0 ∧
        ∀ y ∈ s.2.2.2, τY_slice y.1 y.2 ≠ 0}.Finite := by
    intro a j l m
    refine finite_bulk_derivative_terms exY τY_slice (vY₀ j) a l m ?_
    exact slice_bulk_energy_list_finite Wdeg ρ hρnn hρpos hρfin exY hexY_mem hexY_fib Nbound
      (fun l' m' => vY₀ j l' m' ≠ 0) (fun l' m' => τY_slice l' m' ≠ 0)
      (fun l' m' hne => by by_contra h; exact hne (by dsimp only [vY₀]; exact dif_neg h))
      (fun d u => (hA_k_fin j d u).subset fun k hk => by simpa only [Set.mem_setOf_eq,vY₀,dite_eq_left d.property] using hk)
      hτY_slice_abs l (m + Finsupp.single a 1)
  have hfin_unit : ∀ a j l m,
      {s : effectiveNumericalCurveClasses Xt.structureMap × (L × (K →₀ ℕ)) ×
          (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
        (exY s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.sum = (l, m) ∧
        unitColumn j s.2.1.1 s.2.1.2 ≠ 0 ∧
        τY s.2.2.1.1 (s.2.2.1.2 + Finsupp.single a 1) ≠ 0 ∧
        ∀ y ∈ s.2.2.2, τY y.1 y.2 ≠ 0}.Finite := by
    intro a j l m
    refine finite_bulk_derivative_terms exY τY (unitColumn j) a l m ?_
    refine (((hexY_fib l).prod (Set.finite_singleton ((0 : L), (0 : K →₀ ℕ)))).prod
      (hlistFin_gen τY_fin (Finsupp.degree (m + Finsupp.single a 1)))).image
      (fun p => (p.1.1, p.1.2, p.2)) |>.subset ?_
    rintro ⟨dd, ψ, Λ₁⟩ ⟨hψ, hΛ, hsum⟩
    have hψ0 : ψ = (0, 0) := by
      dsimp only [unitColumn] at hψ
      have : ψ.1 = 0 ∧ ψ.2 = 0 := by by_contra h; exact hψ (if_neg h)
      exact Prod.ext this.1 this.2
    have hΛ_in : ∀ y ∈ Λ₁, y ∈ τY_fin := fun y hy => hτY_mem_fin y (hΛ y hy)
    have hΛ_prop := hτY_list_deg Λ₁ hΛ_in
    have hdd_eq : exY dd = l := by
      have h1 := congrArg Prod.fst hsum
      change exY dd + ψ.1 + Λ₁.sum.1 = l at h1
      rw [congrArg Prod.fst hψ0, hΛ_prop.1, add_zero, add_zero] at h1; exact h1
    have hlen : Λ₁.length ≤ Finsupp.degree (m + Finsupp.single a 1) := by
      have h2 := congrArg Prod.snd hsum
      change (0 : K →₀ ℕ) + ψ.2 + Λ₁.sum.2 = m + Finsupp.single a 1 at h2
      rw [zero_add, congrArg Prod.snd hψ0, zero_add] at h2
      rw [hΛ_prop.2, h2]
    exact ⟨((dd, ψ), Λ₁), ⟨⟨hdd_eq, hψ0⟩, ⟨hlen, hΛ_in⟩⟩, rfl⟩
  exact ⟨hfin_MY_slice,hfin_MY_target,hfin_vY₀,hfin_unit⟩

end HodgeAtoms
