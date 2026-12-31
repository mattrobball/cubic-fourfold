module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.graded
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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.slice_bulk_blowup_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.slice_bulk_blowup_inputs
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

/-- The blowup quantum product acts on the restricted blowup columns and its pullback on the unit columns gives the signed convolution defining the comparison image. -/
@[blueprint "HodgeAtoms.comparison_bulk_blowup_action"]
theorem comparison_bulk_blowup_action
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
    ∀ (D : K → RW →ₗ[A∞] RW),
    (∀ a x d, (D a x).coeff d = if p a = 1 then
      TauCeti.SuperMvPowerSeries.twist p (AlgHom.id A∞ A∞)
        (TauCeti.SuperMvPowerSeries.pderiv p (AlgHom.id A∞ A∞) a (x.coeff d))
      else TauCeti.SuperMvPowerSeries.pderiv p (AlgHom.id A∞ A∞) a (x.coeff d)) →
    let der (a : K) (M : Matrix K K RW) : Matrix K K RW :=
      fun i j => (if p a = 1 ∧ p i = 1 then (-1 : ℤˣ) else 1) •
        ((HahnSeries.single (0 : ℤ) (LaurentPolynomial.T 1) : A∞) • D a (M i j))
    let read (M : Matrix K K RW) (i j : K) (q : ℕ) (l : L) (m : K →₀ ℕ) (n : ℕ) : ℂ :=
      if hl : l.1 ∈ Wdeg then sgn m q * coefW (M i j) ⟨l.1, hl⟩ m l.2 n else 0
    let readX (M : Matrix K K RW) j l m n : HX :=
      ∑ i : IX, read M (.inl i) j i.1 l m n • φX i
    let readZ (M : Matrix K K RW) t j l m n : HZ :=
      ∑ i : IZ, read M (.inr ⟨i.1,t,i.2⟩) j i.1 l m n • φZ i
    ∀ σ : RW →+* RW, (∀ f, IsLoopBulkSubstitution p eW Vθ f (σ f)) →
    (∀ i, ((Vθ i).coeff 0).coeff 0 = 0) →
    (∀ i d m, ((Vθ i).coeff d).coeff m ≠ 0 → (TauCeti.oddDegree p m : ZMod 2) = p i) →
    ∀ τY_slice_RW τY_RW : K → RW,
      (∀ i d m k z, coefW (τY_slice_RW i) d m k z =
          if z = 0 ∧ TauCeti.OddSquarefree p m then bXt.repr (τY_slice (d.val, k) m) i else 0) →
      (∀ i d m k z, coefW (τY_RW i) d m k z =
          if z = 0 ∧ TauCeti.OddSquarefree p m then bXt.repr (τY (d.val, k) m) i else 0) →
      (∀ i, σ (τY_slice_RW i) = τY_RW i) →
    ∃ (nY : ℕ) (cY : Module.Basis (Fin nY) ℂ HY) (dY : Fin nY → ℕ)
      (BY : HY ≃ₗ[ℂ] Module.Dual ℂ HY)
      (corY : effectiveNumericalCurveClasses Xt.structureMap → ℕ → List HY → Module.Dual ℂ HY),
      (∀ i, ∃ x, cY i = DirectSum.of _ (dY i) x) ∧ OrdinaryFundamentalSolutionInputs Xt BY corY ∧
    ∃ M : K → Matrix K K RW,
    (∀ a i j d u k z, coefW ((der a Aθ + M a * Aθ) i j) d u k z =
      if 0 ≤ z then sgn u (Sum.elim (fun a => a.1) (fun a => a.1) i) *
        bXt.repr ((bulkVPrime Xt deg exY (fun _ => 1) cY dY BY corY τY_slice
          (vY₀ j) a (d.val,k) u).coeff z.toNat) i else 0) ∧
    ∀ W : K → RW, (∀ i d m, ((W i).coeff d).coeff m =
      HahnSeries.mapRingHom (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ)
        (((Vθ i).coeff d).coeff m)) →
    (∀ i j d m, ((ΨW i j).coeff d).coeff m ≠ 0 →
      (TauCeti.oddDegree p m : ZMod 2) = p i + p j) →
    let J (b a : K) : Matrix K K RW := Matrix.diagonal fun i =>
      (if p b + p a = 1 ∧ p i = 1 then (-1 : ℤˣ) else 1) • D b (W a)
    ∀ a j l m n,
      let R := ΨW * (∑ b, J a b * (M b).map σ)
      let w := bulkVPrime Xt deg exY (fun _ => 1) cY dY BY corY τY (unitColumn j) a
      (imageX w l m).coeff n = readX R j l m n ∧
      ∀ t, (imageZ t w l m).coeff n = readZ R t j l m n := by
  intro K IX IZ p deg uX uZ Xt cn maps target Wdeg eW stride ex S₀W RW coefW sgn L HX HY HZ φX φZ
  intro hXt A B C Aθ Φθ ΨW Tθ Vθ hcols hTθ hAdmθ hAθ hΦinl hΦinr hIsUnit hSubLoop
  intro V0 U0 UW0 hAdm0 hU0 hUW0 point τY τX τZ entry vX vZ hvX hvZ
  intro sign imageX imageZ unitColumn exY exX exZ chZ sRam aExp τY_slice τX_slice τZ_slice
  intro vY₀ vX₀ vZ₀ D hD der read readX readZ σ hσ hVθ_zero hVθ_par
  intro τY_slice_RW τY_RW hτY_slice_RW hτY_RW hσ_τY
  classical
  -- Step 1: Reindex `bXt` via `Fintype.equivFin`, define homogeneous degrees `dY`, get `BY, corY`.
  let eK : K ≃ Fin (Fintype.card K) := Fintype.equivFin K
  let nY : ℕ := Fintype.card K
  let cY : Module.Basis (Fin nY) ℂ HY := bXt.reindex eK
  let plain : K → ℕ := Sum.elim (fun a => a.1) (fun a => a.1)
  let sliceDegNat : K → ℕ := Sum.elim (fun a => a.1) (fun a => 2 * a.2.1.val + a.1 + 2)
  let sliceDeg : K → ℤ := Sum.elim (fun a => (a.1 : ℤ)) (fun a => (a.1 : ℤ) + 2 * (a.2.1.val : ℤ) + 2)
  let dY : Fin nY → ℕ := fun o => sliceDegNat (eK.symm o)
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
  have hdY_mod2 : ∀ o : Fin nY, (dY o : ZMod 2) = p (eK.symm o) := fun o =>
    hsliceNat_mod2 (eK.symm o)
  have hsgn_slice : ∀ (m : K →₀ ℕ) (k : K), sgn m (sliceDegNat k) = sgn m (plain k) := by
    intro m k
    dsimp only [sgn, sliceDegNat, plain]
    cases k with
    | inl a => rfl
    | inr a =>
      dsimp only [Sum.elim]
      have hmul : TauCeti.oddDegree p m * (2 * a.2.1.val + a.1 + 2) =
          TauCeti.oddDegree p m * a.1 + 2 * (TauCeti.oddDegree p m * (a.2.1.val + 1)) := by ring
      rw [hmul, pow_add, pow_mul (-1 : ℂ) 2, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow, mul_one]
  have hsgn_dY : ∀ (m : K →₀ ℕ) (o : Fin nY), sgn m (dY o) = sgn m (plain (eK.symm o)) :=
    fun m o => hsgn_slice m (eK.symm o)
  have hsgn_sq : ∀ (m : K →₀ ℕ) (q : ℕ), sgn m q * sgn m q = 1 := fun m q => by
    dsimp only [sgn]
    rw [← pow_add, ← two_mul, pow_mul (-1 : ℂ) 2, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow]
  have hcY_repr : ∀ (x : HY) (o : Fin nY), cY.repr x o = bXt.repr x (eK.symm o) := fun x o =>
    bXt.repr_reindex_apply x eK o
  have hcY : ∀ o : Fin nY, ∃ x, cY o = DirectSum.of _ (dY o) x := by
    intro o
    refine ⟨(cY o) (dY o), DirectSum.ext fun q => ?_⟩
    by_cases hq : q = dY o
    · subst hq; rw [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ hq]
      dsimp only [cY]
      rw [Module.Basis.reindex_apply]
      rw [hXt (eK.symm o)]
      exact finiteSliceKirwanClasses_component X I r hr codimension g h bX bZ uX uZ (eK.symm o) q hq
  obtain ⟨_, _, _, _, BY, corY, hInY⟩ := exists_homogeneous_basis_inputs Xt
  -- Step 2: Parity, support, origin zero, absolute Laurent bounds, finiteness, and lower bounds.
  let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
  have hen := masterEffectiveEnergy_pos_and_finite X.over I r hr codimension _ g ampleW
  have hLaurentOne (z : ℤ) : (1 : LaurentPolynomial ℂ).coeff z = if z = 0 then 1 else 0 := by
    exact LaurentPolynomial.coeff_one z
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
  have hτY_slice_supp : ∀ l m, l.1 ∉ Wdeg → τY_slice l m = 0 := fun l m hl => by
    dsimp only [τY_slice]; exact if_neg fun h => hl h.1
  have hτY_supp : ∀ l m, l.1 ∉ Wdeg → τY l m = 0 := fun l m hl => by
    dsimp only [τY]
    exact if_neg fun h0 => hl (by rw [congrArg Prod.fst h0]; exact Wdeg.zero_mem)
  obtain ⟨Nbound,hτY_slice_par,hτY_par,hτY_slice_abs⟩ :=
    slice_bulk_blowup_inputs X I r hr codimension g ampleX ampleW h bX bZ hUnitX hUnitZ frame P one hOne hP bXt hXt A B C Aθ Φθ ΨW Tθ Vθ hcols hTθ hAdmθ hAθ hΦinl hΦinr hIsUnit hSubLoop V0 U0 UW0 hAdm0 hU0 hUW0 vX vZ hvX hvZ
  obtain ⟨ρ, hρnn, hρpos, hρfin⟩ := slice_bulk_positive_energy X I r hr codimension g ampleW K
  have hfibs := slice_bulk_exponent_fibers X I r hr codimension g
  have hexY_mem : ∀ dd, (exY dd).1 ∈ Wdeg := hfibs.2.2.1
  have hexY_fib : ∀ x : L, {dd : effectiveNumericalCurveClasses Xt.structureMap | exY dd = x}.Finite :=
    hfibs.2.2.2.2.2
  let τY_fin : Finset (L × (K →₀ ℕ)) := Finset.univ.image fun b : K => ((0 : L), Finsupp.single b 1)
  have hτY_mem_fin : ∀ y : L × (K →₀ ℕ), τY y.1 y.2 ≠ 0 → y ∈ τY_fin := by
    intro y hy
    dsimp only [τY] at hy
    have hy1 : y.1 = 0 := by by_contra h; exact hy (if_neg h)
    rw [if_pos hy1] at hy
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    have hy2 : y.2 = Finsupp.single b 1 := by by_contra h; exact hb (if_neg h)
    exact Finset.mem_image.mpr ⟨b, Finset.mem_univ b, Prod.ext hy1.symm hy2.symm⟩
  -- Lower bounds via `slice_bulk_blowup_product_bound` and `slice_bulk_blowup_lower_bound`.
  have hdd_lb := slice_bulk_blowup_product_bound X I r hr codimension g cY dY hcY BY corY hInY
  have hlow_MY_slice := slice_bulk_blowup_lower_bound Wdeg lat.1.2.2.2 ρ hρnn hρpos hρfin Xt cY dY BY corY
    (r : ℤ) ((Finset.univ : Finset (Fin nY)).sup dY) exY hexY_mem Nbound hdd_lb τY_slice
    (fun l m k hne => ⟨(hτY_slice_abs l m k hne).1, (hτY_slice_abs l m k hne).2.1, (hτY_slice_abs l m k hne).2.2.1⟩)
  have hlow_MY_target := slice_bulk_blowup_lower_bound Wdeg lat.1.2.2.2 ρ hρnn hρpos hρfin Xt cY dY BY corY
    (r : ℤ) ((Finset.univ : Finset (Fin nY)).sup dY) exY hexY_mem Nbound hdd_lb τY
    (fun l m k hne => by
      have hin := hτY_mem_fin ((l, k), m) hne
      obtain ⟨b, -, hb⟩ := Finset.mem_image.mp hin
      have hl0 : (l, k) = (0 : L) := (congrArg Prod.fst hb).symm
      have hm_eq : m = Finsupp.single b 1 := (congrArg Prod.snd hb).symm
      refine ⟨by rw [show l = 0 from congrArg Prod.fst hl0]; exact Wdeg.zero_mem, fun h0 => ?_, ?_⟩
      · have hdeg := congrArg (Finsupp.degree : (K →₀ ℕ) →+ ℕ) (hm_eq.symm.trans (congrArg Prod.snd h0))
        simp at hdeg
      · rw [show k = 0 from congrArg Prod.snd hl0]; omega)
  obtain ⟨hfin_MY_slice,hfin_MY_target,hfin_vY₀,hfin_unit⟩ :=
    slice_bulk_blowup_finite X I r hr codimension g ampleX ampleW h bX bZ hUnitX hUnitZ frame P one hOne hP bXt hXt A B C Aθ Φθ ΨW Tθ Vθ hcols hTθ hAdmθ hAθ
      hΦinl hΦinr hIsUnit hSubLoop V0 U0 UW0 hAdm0 hU0 hUW0 vX vZ hvX hvZ Nbound hτY_slice_abs
  -- Step 3: `exists_bulkStarMatrix` twice, `bulkVPrime_eq_matrix_deriv_add_mul` on `A` and unit.
  obtain ⟨M_slice_fin, hM_slice_coef, hM_slice_par⟩ := exists_bulkStarMatrix Xt Wdeg eW p deg hp_iff
    exY (fun _ => 1) cY dY hcY BY corY hInY τY_slice hτY_slice_par hlow_MY_slice hen.2
  obtain ⟨M_target_fin, hM_target_coef, hM_target_par⟩ := exists_bulkStarMatrix Xt Wdeg eW p deg hp_iff
    exY (fun _ => 1) cY dY hcY BY corY hInY τY hτY_par hlow_MY_target hen.2
  let M : K → Matrix K K RW := fun a i j => M_slice_fin a (eK i) (eK j)
  let M_target : K → Matrix K K RW := fun a i j => M_target_fin a (eK i) (eK j)
  let Aθ_fin : Matrix (Fin nY) K RW := fun o j => Aθ (eK.symm o) j
  have hAθ_fin_coef : ∀ (α : Fin nY) (j : K) (d : Wdeg) (ν : K →₀ ℕ) (k z : ℤ),
      coefW (Aθ_fin α j) d ν k z =
        if 0 ≤ z ∧ TauCeti.OddSquarefree p ν then
          sgn ν (dY α) * cY.repr ((vY₀ j (d.val, k) ν).coeff z.toNat) α
        else 0 := by
    intro α j d ν k z
    by_cases hsq : TauCeti.OddSquarefree p ν
    · rw [show coefW (Aθ_fin α j) d ν k z = coefW (Aθ (eK.symm α) j) d ν k z from rfl,
        hAθ (eK.symm α) j d ν k z, hsgn_dY ν α, hcY_repr _ α]
      dsimp only [vY₀]
      rw [dif_pos d.property]
      by_cases hz : 0 ≤ z <;> simp [hz, hsq, plain]
    · have hc0 : ((Aθ (eK.symm α) j).coeff d).coeff ν = 0 :=
        ((Aθ (eK.symm α) j).coeff d).coeff_eq_zero_of_not_oddSquarefree hsq
      change ((((Aθ (eK.symm α) j).coeff d).coeff ν).coeff k).coeff z = _
      rw [hc0, HahnSeries.coeff_zero, if_neg (fun h => hsq h.2)]
      rfl
  have hvY₀_supp : ∀ j l m, l.1 ∉ Wdeg → vY₀ j l m = 0 := fun j l m hl => by
    dsimp only [vY₀]; exact dif_neg hl
  have hActionA := bulkVPrime_eq_matrix_deriv_add_mul Xt Wdeg eW hen.1 hen.2 p deg hp_iff
    exY (fun _ => 1) cY dY hcY BY corY hInY τY_slice hτY_slice_supp hτY_slice_par hexY_mem
    hfin_MY_slice D hD M_slice_fin hM_slice_coef hM_slice_par vY₀ hvY₀_supp Aθ_fin hAθ_fin_coef hfin_vY₀
  have hder_eq : ∀ a i j,
      ((der a Aθ + M a * Aθ) i j) =
        (Matrix.of (fun o k => (if p a = 1 ∧ (dY o : ZMod 2) = 1 then (-1 : ℤˣ) else 1) •
            ((HahnSeries.single (0 : ℤ) (LaurentPolynomial.T 1) : A∞) • D a (Aθ_fin o k))) +
          M_slice_fin a * Aθ_fin) (eK i) j := by
    intro a i j
    erw [Matrix.add_apply, Matrix.add_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.mul_apply]
    dsimp only [der, Aθ_fin, M]
    congr 1
    · rw [hdY_mod2 (eK i), eK.symm_apply_apply]
    · rw [← eK.sum_comp]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [eK.symm_apply_apply]
  refine ⟨nY, cY, dY, BY, corY, hcY, hInY, M, ?_, ?_⟩
  · intro a i j d u k z
    rw [hder_eq a i j]
    by_cases hz : 0 ≤ z
    · rw [if_pos hz]
      have hzeq : z = (z.toNat : ℤ) := (Int.toNat_of_nonneg hz).symm
      rw [hzeq]
      have hpos := hActionA.2 a (eK i) j d u k z.toNat
      rw [hcY_repr _ (eK i), eK.symm_apply_apply] at hpos
      rw [← show sgn u (dY (eK i)) = sgn u (plain i) by rw [hsgn_dY, eK.symm_apply_apply]]
      rw [Int.toNat_natCast]
      exact hpos
    · rw [if_neg hz]
      exact hActionA.1 a (eK i) j d u k z (lt_of_not_ge hz)
  -- Step 4: Chain rule, unit derivative = 0, `rightConv_eq_matrix_mul`, reindex under `finsum`.
  · intro W hW hΨW_par J
    have hchain_fin := bulkStarMatrix_subst_chain Xt Wdeg eW hen.1 hen.2 p deg hp_iff
      exY hexY_mem (fun _ => 1) cY dY BY corY Vθ hVθ_zero hVθ_par σ hσ D hD W hW
      τY_slice τY hτY_slice_supp hτY_supp hfin_MY_slice hlow_MY_slice hfin_MY_target
      (fun o => τY_slice_RW (eK.symm o)) (fun o => τY_RW (eK.symm o))
      (fun o d m k z => by rw [hcY_repr _ o]; exact hτY_slice_RW _ _ _ _ _)
      (fun o d m k z => by rw [hcY_repr _ o]; exact hτY_RW _ _ _ _ _)
      (fun o => hσ_τY (eK.symm o))
      M_slice_fin M_target_fin hM_slice_coef hM_target_coef
    have hchain : ∀ a : K, ∑ b : K, J a b * (M b).map σ = M_target a := by
      intro a
      ext i j : 1
      have hfin_ij := congrFun (congrFun (hchain_fin a) (eK i)) (eK j)
      simp only [J, Matrix.sum_apply, Matrix.diagonal_mul, Matrix.map_apply] at hfin_ij ⊢
      refine (Finset.sum_congr rfl fun b _ => ?_).trans hfin_ij
      change ((if p a + p b = 1 ∧ p i = 1 then (-1 : ℤˣ) else 1) • D a (W b)) * σ (M_slice_fin b (eK i) (eK j)) =
        ((if p a + p b = 1 ∧ (dY (eK i) : ZMod 2) = 1 then (-1 : ℤˣ) else 1) • D a (W b)) * σ (M_slice_fin b (eK i) (eK j))
      rw [hdY_mod2 (eK i), eK.symm_apply_apply]
    -- Apply `bulkVPrime_eq_matrix_deriv_add_mul` to `unitColumn` and `τY` with `U_mat`.
    let U_mat : Matrix (Fin nY) K RW := fun o j => if o = eK j then 1 else 0
    have hunit_supp : ∀ j l m, l.1 ∉ Wdeg → unitColumn j l m = 0 := fun j l m hl => by
      dsimp only [unitColumn]
      exact if_neg fun h => hl (by rw [congrArg Prod.fst h.1]; exact Wdeg.zero_mem)
    have hU_coef : ∀ (α : Fin nY) (j : K) (d : Wdeg) (ν : K →₀ ℕ) (k z : ℤ),
        coefW (U_mat α j) d ν k z =
          if 0 ≤ z ∧ TauCeti.OddSquarefree p ν then
            sgn ν (dY α) * cY.repr ((unitColumn j (d.val, k) ν).coeff z.toNat) α
          else 0 := by
      intro α j d ν k z
      dsimp only [U_mat, coefW, unitColumn]
      have hrepr_self : cY.repr (bXt j) α = if α = eK j then 1 else 0 := by
        rw [hcY_repr (bXt j) α, Module.Basis.repr_self, Finsupp.single_apply]
        by_cases h : α = eK j
        · rw [if_pos h, if_pos (by rw [h, eK.symm_apply_apply])]
        · rw [if_neg h, if_neg (fun h' => h (by rw [h', eK.apply_symm_apply]))]
      by_cases hα : α = eK j
      · rw [if_pos hα]
        by_cases h0 : d = 0 ∧ ν = 0 ∧ k = 0 ∧ z = 0
        · rcases h0 with ⟨rfl, rfl, rfl, rfl⟩
          have h1 : ((((1 : RW).coeff 0).coeff 0).coeff 0).coeff 0 = 1 := by
            rw [TauCeti.NovikovSeries.coeff_one, if_pos rfl, TauCeti.SuperMvPowerSeries.coeff_one,
              if_pos rfl, HahnSeries.coeff_one, if_pos rfl, hLaurentOne, if_pos rfl]
          rw [h1, if_pos ⟨le_refl 0, TauCeti.oddSquarefree_zero p⟩, if_pos ⟨rfl, rfl⟩,
            Int.toNat_zero, Polynomial.coeff_C_zero, hrepr_self, if_pos hα]
          dsimp only [sgn]; simp
        · have hlhs : ((((1 : RW).coeff d).coeff ν).coeff k).coeff z = 0 := by
            by_cases hd : d = 0
            · subst hd; rw [TauCeti.NovikovSeries.coeff_one, if_pos rfl]
              by_cases hν : ν = 0
              · subst hν; rw [TauCeti.SuperMvPowerSeries.coeff_one, if_pos rfl]
                by_cases hk : k = 0
                · subst hk; rw [HahnSeries.coeff_one, if_pos rfl]
                  have hz : z ≠ 0 := fun hz => h0 ⟨rfl, rfl, rfl, hz⟩
                  rw [hLaurentOne, if_neg hz]
                · rw [HahnSeries.coeff_one, if_neg hk]; rfl
              · rw [TauCeti.SuperMvPowerSeries.coeff_one, if_neg hν, HahnSeries.coeff_zero]; rfl
            · rw [TauCeti.NovikovSeries.coeff_one, if_neg hd]; rfl
          rw [hlhs]
          symm
          split_ifs with h1 h2
          · have hd : d = 0 := Subtype.ext (congrArg Prod.fst h2.1)
            have hk : k = 0 := congrArg Prod.snd h2.1
            have hz : z ≠ 0 := fun hz => h0 ⟨hd, h2.2, hk, hz⟩
            have hzn : z.toNat ≠ 0 := by omega
            rw [Polynomial.coeff_C, if_neg hzn, map_zero, Finsupp.zero_apply, mul_zero]
          · simp
          · rfl
      · rw [if_neg hα]
        have hlhs : ((((0 : RW).coeff d).coeff ν).coeff k).coeff z = 0 := rfl
        rw [hlhs]
        symm
        split_ifs with h1 h2
        · by_cases hzn : z.toNat = 0
          · rw [Polynomial.coeff_C, if_pos hzn, hrepr_self, if_neg hα, mul_zero]
          · rw [Polynomial.coeff_C, if_neg hzn, map_zero, Finsupp.zero_apply, mul_zero]
        · simp
        · rfl
    have hActionU := bulkVPrime_eq_matrix_deriv_add_mul Xt Wdeg eW hen.1 hen.2 p deg hp_iff
      exY (fun _ => 1) cY dY hcY BY corY hInY τY hτY_supp hτY_par hexY_mem
      hfin_MY_target D hD M_target_fin hM_target_coef hM_target_par unitColumn hunit_supp U_mat hU_coef hfin_unit
    have hD_one : ∀ a : K, D a (1 : RW) = 0 := by
      intro a
      ext d
      rw [hD a 1 d, TauCeti.NovikovSeries.coeff_one, TauCeti.NovikovSeries.coeff_zero]
      by_cases hd : d = 0
      · rw [if_pos hd, TauCeti.SuperMvPowerSeries.pderiv_one]
        split_ifs <;> simp
      · rw [if_neg hd, map_zero]
        split_ifs <;> simp
    have hDU_zero : ∀ a o j, D a (U_mat o j) = 0 := by
      intro a o j
      dsimp only [U_mat]
      split_ifs
      · exact hD_one a
      · exact map_zero (D a)
    have hMU_eq : ∀ a o j,
        (Matrix.of (fun o' j' => (if p a = 1 ∧ (dY o' : ZMod 2) = 1 then (-1 : ℤˣ) else 1) •
            ((HahnSeries.single (0 : ℤ) (LaurentPolynomial.T 1) : A∞) • D a (U_mat o' j'))) +
          M_target_fin a * U_mat) o j = M_target_fin a o (eK j) := by
      intro a o j
      rw [Matrix.add_apply, Matrix.of_apply, hDU_zero]
      have hzero : ∀ (u : ℤˣ) (v : A∞), u • (v • (0 : RW)) = (0 : RW) := by
        intro u v
        refine TauCeti.NovikovSeries.ext fun d =>
          TauCeti.SuperMvPowerSeries.ext (funext fun m => ?_)
        rw [novikovSuper_coeff_units_smul, TauCeti.NovikovSeries.coeff_smul,
          TauCeti.SuperMvPowerSeries.coeff_smul, TauCeti.NovikovSeries.coeff_zero,
          TauCeti.SuperMvPowerSeries.coeff_zero, smul_zero, smul_zero]
      erw [hzero, zero_add, Matrix.mul_apply]
      dsimp only [U_mat]
      rw [Finset.sum_eq_single (eK j)]
      · rw [ite_eq_left rfl]
        exact (inferInstance : Ring RW).mul_one _
      · intro α _ hne
        rw [ite_eq_right hne]
        exact (inferInstance : Ring RW).mul_zero _
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    let wFam (j a : K) := bulkVPrime Xt deg exY (fun _ => 1) cY dY BY corY τY (unitColumn j) a
    let sScal (a i j : K) (l : L) (u : K →₀ ℕ) : Polynomial ℂ :=
      if l.1 ∈ Wdeg then Polynomial.C (bXt.repr ((wFam j a l u).coeff 0) i) else 0
    have hM_target_sScal : ∀ a i j d u k z,
        coefW (M_target a i j) d u k z =
          if 0 ≤ z ∧ TauCeti.OddSquarefree p u then
            sgn u (plain i) * (sScal a i j (d.val, k) u).coeff z.toNat
          else 0 := by
      intro a i j d u k z
      by_cases hcond : z = 0 ∧ TauCeti.OddSquarefree p u
      · rcases hcond with ⟨rfl, hsq⟩
        rw [if_pos ⟨le_refl 0, hsq⟩]
        dsimp only [sScal]
        rw [if_pos d.property, Int.toNat_zero, Polynomial.coeff_C_zero]
        have hact := hActionU.2 a (eK i) j d u k 0
        rw [hcY_repr _ (eK i), eK.symm_apply_apply] at hact
        rw [← show sgn u (dY (eK i)) = sgn u (plain i) by rw [hsgn_dY,eK.symm_apply_apply]]
        exact (congrArg (fun x => coefW x d u k 0) (hMU_eq a (eK i) j).symm).trans hact
      · have h0 : coefW (M_target a i j) d u k z = 0 := by
          change coefW (M_target_fin a (eK i) (eK j)) d u k z = 0
          exact (hM_target_coef a (eK i) (eK j) d u k z).trans (ite_eq_right hcond)
        rw [h0]
        symm
        by_cases h1 : 0 ≤ z ∧ TauCeti.OddSquarefree p u
        · rw [if_pos h1]
          have hzne : z ≠ 0 := fun hz => hcond ⟨hz, h1.2⟩
          have hzn : z.toNat ≠ 0 := by omega
          dsimp only [sScal]
          rw [if_pos d.property, Polynomial.coeff_C, if_neg hzn, mul_zero]
        · exact if_neg h1
    intro a j l m n
    dsimp only
    rw [hchain a]
    exact slice_bulk_blowup_image X I r hr codimension g ampleX ampleW h bX bZ hUnitX hUnitZ frame P one hOne hP bXt hXt A B C Aθ Φθ ΨW Tθ Vθ hcols hTθ hAdmθ hAθ hΦinl hΦinr hIsUnit hSubLoop V0 U0 UW0 hAdm0 hU0 hUW0 vX vZ hvX hvZ
      nY cY dY BY corY hInY hΨW_par M_target hM_target_sScal a j l m n

end HodgeAtoms
