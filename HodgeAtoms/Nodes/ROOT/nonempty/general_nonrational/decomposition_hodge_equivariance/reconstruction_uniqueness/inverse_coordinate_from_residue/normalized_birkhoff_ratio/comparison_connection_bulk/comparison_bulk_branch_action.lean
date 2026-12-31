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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.source_comparison.cohomology_bases
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.homogeneous_basis_inputs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_bounds
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.center_fourier_columns.center_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_finiteness_origin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_finiteness_fin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.finite_bulk_derivative_terms
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.positive_energy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.exponent_fibers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.slice_branch_bounds
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.regular_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.signed_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_origin
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.bulk_block_rows
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.bulk_column_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.bulk_branch_columns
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

local notation "Blk(" A "," B ")" => Matrix.fromBlocks A 0 0
  ((Matrix.blockDiagonal B).submatrix (fun x => (⟨x.1, x.2.2⟩, x.2.1)) fun x => (⟨x.1, x.2.2⟩, x.2.1))

/-- The base and center quantum products act on the restricted columns and after changing coordinates their block action computes the covariant derivatives of the normalized columns. -/
@[blueprint "HodgeAtoms.comparison_bulk_branch_action"]
theorem comparison_bulk_branch_action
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
    ∀ (τX_slice_RW τX_RW : IX → RW) (τZ_slice_RW τZ_RW : Fin (r - 1) → IZ → RW),
      (∀ i d m k z, coefW (τX_slice_RW i) d m k z =
          if z = 0 ∧ TauCeti.OddSquarefree p m then (bX i.1).repr ((τX_slice (d.val, k) m) i.1) i.2 else 0) →
      (∀ i d m k z, coefW (τX_RW i) d m k z =
          if z = 0 ∧ TauCeti.OddSquarefree p m then (bX i.1).repr ((τX (d.val, k) m) i.1) i.2 else 0) →
      (∀ i, σ (τX_slice_RW i) = τX_RW i) →
      (∀ t i d m k z, coefW (τZ_slice_RW t i) d m k z =
          if z = 0 ∧ TauCeti.OddSquarefree p m then
            (bZ i.1).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
              (τZ_slice t (d.val, k) m)) i.1) i.2 else 0) →
      (∀ t i d m k z, coefW (τZ_RW t i) d m k z =
          if z = 0 ∧ TauCeti.OddSquarefree p m then
            (bZ i.1).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
              (τZ t (d.val, k) m)) i.1) i.2 else 0) →
      (∀ t i, σ (τZ_slice_RW t i) = τZ_RW t i) →
    ∃ (nX nZ : ℕ) (cX : Module.Basis (Fin nX) ℂ HX) (cZ : Module.Basis (Fin nZ) ℂ HZ)
      (dX : Fin nX → ℕ) (dZ : Fin nZ → ℕ)
      (BX : HX ≃ₗ[ℂ] Module.Dual ℂ HX) (BZ : HZ ≃ₗ[ℂ] Module.Dual ℂ HZ)
      (corX : effectiveNumericalCurveClasses X.structureMap → ℕ → List HX → Module.Dual ℂ HX)
      (corZ : effectiveNumericalCurveClasses cn.1.structureMap → ℕ → List HZ → Module.Dual ℂ HZ),
      (∀ i, ∃ x, cX i = DirectSum.of _ (dX i) x) ∧ (∀ i, ∃ x, cZ i = DirectSum.of _ (dZ i) x) ∧
      OrdinaryFundamentalSolutionInputs X BX corX ∧ OrdinaryFundamentalSolutionInputs cn.1 BZ corZ ∧
    ∃ M : K → Matrix K K RW,
    (∀ a (i : IX) j d u k z, coefW ((der a Φθ + M a * Φθ) (.inl i) j) d u k z =
      if 0 ≤ z then sgn u i.1 *
        (bX i.1).repr (((bulkVPrime X deg exX (fun _ => 1) cX dX BX corX τX_slice
          (vX₀ j) a (d.val,k) u).coeff z.toNat) i.1) i.2 else 0) ∧
    (∀ a (t : Fin (r - 1)) (i : IZ) j d u k z, coefW ((der a Φθ + M a * Φθ) (.inr ⟨i.1,t,i.2⟩) j) d u k z =
      if 0 ≤ z then sgn u i.1 *
        (bZ i.1).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
          ((bulkVPrime cn.1 deg exZ (chZ t) cZ dZ BZ corZ (τZ_slice t)
            (vZ₀ t j) a (d.val,k) u).coeff z.toNat)) i.1) i.2 else 0) ∧
    ∀ W : K → RW, (∀ i d m, ((W i).coeff d).coeff m =
      HahnSeries.mapRingHom (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ)
        (((Vθ i).coeff d).coeff m)) →
    (∀ i j d m, ((ΨW i j).coeff d).coeff m ≠ 0 →
      (TauCeti.oddDegree p m : ZMod 2) = p i + p j) →
    let J (b a : K) : Matrix K K RW := Matrix.diagonal fun i =>
      (if p b + p a = 1 ∧ p i = 1 then (-1 : ℤˣ) else 1) • D b (W a)
    ∀ a j l m n,
      let R := der a ΨW + (∑ b, J a b * (M b).map σ) * ΨW
      (bulkVPrime X deg exX (fun _ => 1) cX dX BX corX τX (vX j) a l m).coeff n =
        readX R j l m n ∧
      ∀ t, (bulkVPrime cn.1 deg exZ (chZ t) cZ dZ BZ corZ (τZ t) (vZ t j) a l m).coeff n =
        readZ R t j l m n := by
  classical
  intro K IX IZ p deg uX uZ Xt cn maps target Wdeg eW stride ex S₀W RW coefW sgn L HX HY HZ φX φZ
  intro hXt A B C Aθ Φθ ΨW Tθ Vθ hcols hTθ hAdmθ hAθ hΦinl hΦinr hIsUnit hSubLoop
  intro V U UW hAdm0 hNsub hUW point τY τX τZ entry
  intro vX vZ hvX hvZ sign imageX imageZ unitColumn exY exX exZ chZ sRam aExp
  intro τY_slice τX_slice τZ_slice vY₀ vX₀ vZ₀
  intro D hD der read readX readZ σ hσ hVθ_zero hVθ_par
  intro τX_slice_RW τX_RW τZ_slice_RW τZ_RW hτX_slice_RW hτX_RW hσ_τX hτZ_slice_RW hτZ_RW hσ_τZ
  -- 1. Cohomology bases for X and Z, reindexed to Fin nX / Fin nZ, plus duality and correlator inputs.
  have hinv_pb : ∀ x : HZ, ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv) x = x :=
    comparison_center_inv_pullback X I r hr codimension
  have hhom_pb : ∀ x : HZ, ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom) x = x :=
    masterCenterNormalData_pullback_apply X I r hr codimension
  obtain ⟨BX_sig, hBX_sig_val, hBX_sig_repr⟩ := exists_directSum_basis bX
  obtain ⟨BZ_sig, hBZ_sig_val, hBZ_sig_repr⟩ := exists_directSum_basis bZ
  let eX : IX ≃ Fin (Fintype.card IX) := Fintype.equivFin IX
  let eZ : IZ ≃ Fin (Fintype.card IZ) := Fintype.equivFin IZ
  let nX : ℕ := Fintype.card IX
  let nZ : ℕ := Fintype.card IZ
  let cX : Module.Basis (Fin nX) ℂ HX := BX_sig.reindex eX
  let cZ : Module.Basis (Fin nZ) ℂ HZ := BZ_sig.reindex eZ
  let dX : Fin nX → ℕ := fun o => (eX.symm o).1
  let dZ : Fin nZ → ℕ := fun o => (eZ.symm o).1
  have hcX_val : ∀ o : Fin nX, cX o = φX (eX.symm o) := fun o =>
    (Module.Basis.reindex_apply BX_sig eX o).trans (hBX_sig_val (eX.symm o))
  have hcZ_val : ∀ o : Fin nZ, cZ o = φZ (eZ.symm o) := fun o => by
    refine (Module.Basis.reindex_apply BZ_sig eZ o).trans ?_
    rw [hBZ_sig_val]
    dsimp only [φZ]
    exact (hhom_pb (DirectSum.of _ (eZ.symm o).1
      (bZ (eZ.symm o).1 (eZ.symm o).2))).symm
  have hcX_val_eX : ∀ i : IX, cX (eX i) = φX i := fun i => by
    simpa only [Equiv.symm_apply_apply] using hcX_val (eX i)
  have hcZ_val_eX : ∀ i : IZ, cZ (eZ i) = φZ i := fun i => by
    simpa only [Equiv.symm_apply_apply] using hcZ_val (eZ i)
  have hcX_hom : ∀ o : Fin nX, ∃ x, cX o = DirectSum.of _ (dX o) x := fun o =>
    ⟨bX (eX.symm o).1 (eX.symm o).2, hcX_val o⟩
  have hcZ_hom : ∀ o : Fin nZ, ∃ x, cZ o = DirectSum.of _ (dZ o) x := fun o =>
    ⟨bZ (eZ.symm o).1 (eZ.symm o).2,
      (Module.Basis.reindex_apply BZ_sig eZ o).trans (hBZ_sig_val (eZ.symm o))⟩
  have hcX_repr : ∀ y (o : Fin nX), cX.repr y o = (bX (eX.symm o).1).repr (y (eX.symm o).1) (eX.symm o).2 :=
    fun y o => (Module.Basis.repr_reindex_apply BX_sig y eX o).trans (hBX_sig_repr y (eX.symm o))
  have hcZ_repr : ∀ y (o : Fin nZ), cZ.repr y o = (bZ (eZ.symm o).1).repr (y (eZ.symm o).1) (eZ.symm o).2 :=
    fun y o => (Module.Basis.repr_reindex_apply BZ_sig y eZ o).trans (hBZ_sig_repr y (eZ.symm o))
  have hcX_repr_eX : ∀ y (i : IX), cX.repr y (eX i) = (bX i.1).repr (y i.1) i.2 := fun y i => by
    rw [hcX_repr, Equiv.symm_apply_apply]
  have hcZ_repr_eZ : ∀ y (i : IZ), cZ.repr y (eZ i) = (bZ i.1).repr (y i.1) i.2 := fun y i => by
    rw [hcZ_repr, Equiv.symm_apply_apply]
  obtain ⟨_, _, _, -, BX, corX, hiX⟩ := exists_homogeneous_basis_inputs X
  obtain ⟨_, _, _, -, BZ, corZ, hiZ⟩ := exists_homogeneous_basis_inputs cn.1
  -- 2. Finiteness, origin, parity, lower bounds, and ΨW regularity.
  have hen := masterEffectiveEnergy_pos_and_finite X.over I r hr codimension
    ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g ampleW
  have hp_deg : ∀ i : K, Odd (deg i) ↔ p i = 1 := fun i => by
    cases i with
    | inl a =>
      change Odd (a.1 : ℤ) ↔ (a.1 : ZMod 2) = 1
      rw [Int.odd_natCast, ZMod.natCast_eq_one_iff_odd]
    | inr a =>
      change Odd (a.1 : ℤ) ↔ (a.1 : ZMod 2) = 1
      rw [Int.odd_natCast, ZMod.natCast_eq_one_iff_odd]
  obtain ⟨hU0, hτX_origin, hτZ_origin, -, hτX_par, hτZ_par⟩ :=
    comparison_finiteness_origin X I r hr codimension g ampleX ampleW h bX bZ hUnitX hUnitZ
      frame P one hOne hP bXt hXt A B C Aθ Φθ ΨW Tθ Vθ hcols hTθ hAdmθ hAθ hΦinl hΦinr
      hIsUnit hSubLoop V U UW hAdm0 hNsub hUW vX vZ hvX hvZ
  obtain ⟨-, hfin_vX_3, hfin_vZ_3⟩ :=
    comparison_finiteness_fin X I r hr codimension g ampleX ampleW h bX bZ hUnitX hUnitZ
      frame P one hOne hP bXt hXt A B C Aθ Φθ ΨW Tθ Vθ hcols hTθ hAdmθ hAθ hΦinl hΦinr
      hIsUnit hSubLoop V U UW hAdm0 hNsub hUW vX vZ hvX hvZ hU0 hτX_origin hτZ_origin
  have hfin_vX : ∀ (a j : K) (l : L) (m : K →₀ ℕ),
      {s : effectiveNumericalCurveClasses X.structureMap × (L × (K →₀ ℕ)) ×
          (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
        (exX s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.sum = (l, m) ∧
        vX j s.2.1.1 s.2.1.2 ≠ 0 ∧
        τX s.2.2.1.1 (s.2.2.1.2 + Finsupp.single a 1) ≠ 0 ∧
        ∀ y ∈ s.2.2.2, τX y.1 y.2 ≠ 0}.Finite :=
    fun a j l m => finite_bulk_derivative_terms exX τX (vX j) a l m (hfin_vX_3 j l (m + Finsupp.single a 1))
  have hfin_vZ : ∀ (t : Fin (r - 1)) (a j : K) (l : L) (m : K →₀ ℕ),
      {s : effectiveNumericalCurveClasses cn.1.structureMap × (L × (K →₀ ℕ)) ×
          (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
        (exZ s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.sum = (l, m) ∧
        vZ t j s.2.1.1 s.2.1.2 ≠ 0 ∧
        τZ t s.2.2.1.1 (s.2.2.1.2 + Finsupp.single a 1) ≠ 0 ∧
        ∀ y ∈ s.2.2.2, τZ t y.1 y.2 ≠ 0}.Finite :=
    fun t a j l m => finite_bulk_derivative_terms exZ (τZ t) (vZ t j) a l m (hfin_vZ_3 t j l (m + Finsupp.single a 1))
  obtain ⟨ρ, -, hρpos, hρfin⟩ :=
    slice_bulk_positive_energy X I r hr codimension g ampleW K
  obtain ⟨hexX_mem, hexZ_mem, -, hexX_fib, hexZ_fib, -⟩ :=
    slice_bulk_exponent_fibers X I r hr codimension g
  have hb := slice_bulk_branch_bounds X I r hr codimension g ampleW h bX bZ hUnitX hUnitZ
      frame P one hOne hP bXt hXt V U UW hAdm0 hNsub hUW hU0 hτX_origin hτZ_origin
  have hτX_slice_supp := hb.1
  have hτX_supp := hb.2.1
  have hτZ_slice_supp := hb.2.2.1
  have hτZ_supp := hb.2.2.2.1
  have hτX_slice_par := hb.2.2.2.2.1
  have hτZ_slice_par := hb.2.2.2.2.2.1
  have hτX_slice_origin := hb.2.2.2.2.2.2.1
  have hτZ_slice_origin := hb.2.2.2.2.2.2.2.1
  have hfin_MX_slice := hb.2.2.2.2.2.2.2.2.1
  have hfin_MX_target := hb.2.2.2.2.2.2.2.2.2.1
  have hfin_MZ_slice := hb.2.2.2.2.2.2.2.2.2.2.1
  have hfin_MZ_target := hb.2.2.2.2.2.2.2.2.2.2.2.1
  have hlow_MX_slice := hb.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlow_MX_target := hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlow_MZ_slice := hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlow_MZ_target := hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hboundX := hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hboundZ := hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  -- Regularity of `ΨW` via `loopComparison_nonneg`
  have hΨW_nonneg : ∀ i j d m k (z : ℤ), z < 0 → coefW (ΨW i j) d m k z = 0 := by
    have ha0 := IritaniFiniteSliceComparisonColumns.blowupOrigin X I r hr codimension g ampleW h
      bX bZ hUnitX hUnitZ frame one hOne P A B C hcols
    have hinit := signedBlowup_isUnit (inst := inferInstanceAs (DecidableEq K))
      p eW hen.1 hen.2 bXt (Sum.elim (fun i => i.1) (fun i => i.1))
      (fun j k => A j 0 0 k) (fun j k => by rw [hXt]; exact ha0 j k)
      Aθ (fun i j k z => hAθ i j 0 0 k z)
    have key := loopComparison_nonneg p eW hen.1 hen.2 Vθ Aθ Φθ ΨW
    have hdec : (fun a b : K => LinearOrder.toDecidableEq a b) =
        (inferInstanceAs (DecidableEq K)) := Subsingleton.elim _ _
    rw [hdec] at key
    refine key hIsUnit hinit.2 ?_ ?_ hSubLoop
    · intro i j d m k z hz
      exact (hAθ i j d m k z).trans (ite_eq_right (not_le.mpr hz))
    · rintro (i | ⟨q, l, i⟩) j d m k z hz
      · exact (hΦinl i j d m k z).trans (ite_eq_right (not_le.mpr hz))
      · exact (hΦinr l ⟨q, i⟩ j d m k z).trans (ite_eq_right (not_le.mpr hz))
  -- 3. The coordinates of a class, and the columns on the slice in these coordinates.
  let rX (i : IX) (y : HX) : ℂ := (bX i.1).repr (y i.1) i.2
  let rZ (i : IZ) (y : HZ) : ℂ :=
    (bZ i.1).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv) y) i.1) i.2
  have hrX : ∀ i y, cX.repr y (eX i) = rX i y := fun i y => hcX_repr_eX y i
  have hrZ : ∀ i y, cZ.repr y (eZ i) = rZ i y := fun i y =>
    (hcZ_repr_eZ y i).trans (congrArg (fun w : HZ => (bZ i.1).repr (w i.1) i.2) (hinv_pb y).symm)
  have hvX₀_supp : ∀ j l m, l.1 ∉ Wdeg → vX₀ j l m = 0 := fun j l m hl => dite_eq_right hl
  have hvZ₀_supp : ∀ t j l m, l.1 ∉ Wdeg → vZ₀ t j l m = 0 := fun t j l m hl => dite_eq_right hl
  have hvX₀_val : ∀ j (d : Wdeg) k m, vX₀ j (d.val, k) m = B j d m k := fun j d k m =>
    dite_eq_left d.property
  have hvZ₀_val : ∀ t j (d : Wdeg) k m, vZ₀ t j (d.val, k) m = C t j d m k := fun t j d k m =>
    dite_eq_left d.property
  have hΦX : ∀ (i : IX) j d m k z, coefW (Φθ (.inl i) j) d m k z =
      if 0 ≤ z then sgn m i.1 * rX i ((vX₀ j (d.val, k) m).coeff z.toNat) else 0 :=
    fun i j d m k z => by rw [hvX₀_val]; exact hΦinl i j d m k z
  have hΦZ : ∀ t (i : IZ) j d m k z, coefW (Φθ (.inr ⟨i.1, t, i.2⟩) j) d m k z =
      if 0 ≤ z then sgn m i.1 * rZ i ((vZ₀ t j (d.val, k) m).coeff z.toNat) else 0 :=
    fun t i j d m k z => by rw [hvZ₀_val]; exact hΦinr t i j d m k z
  -- 4. The matrix of quantum products on each branch.
  obtain ⟨MX, hMX, hMX'⟩ := bulkBranch_columns_action X Wdeg eW hen.1 hen.2 p deg hp_deg exX
    hexX_mem (fun _ => 1) eX (fun i => i.1) cX hcX_hom φX hcX_val_eX rX hrX BX corX hiX
    Vθ hVθ_zero hVθ_par σ hσ D hD τX_slice τX hτX_slice_supp hτX_supp hτX_slice_par hτX_par
    hfin_MX_slice hfin_MX_target hlow_MX_slice hlow_MX_target τX_slice_RW τX_RW
    hτX_slice_RW hτX_RW hσ_τX vX₀ vX hvX₀_supp
    (fun a j => bulkColumn_derivative_finite X Wdeg eW p exX ρ hρpos hρfin hexX_fib hexX_mem
      τX_slice hτX_slice_supp (hτX_slice_origin 0 le_rfl) hboundX eX cX rX hrX (fun i => i.1)
      (fun i => Φθ (.inl i) j) (vX₀ j) (hvX₀_supp j) (fun i => hΦX i j) a)
    hfin_vX (fun i => Φθ (.inl i)) (fun i => ΨW (.inl i)) hΦX (fun i => hΨW_nonneg (.inl i)) hvX
  have hbranchZ := fun t : Fin (r - 1) =>
    bulkBranch_columns_action cn.1 Wdeg eW hen.1 hen.2 p deg hp_deg exZ
    hexZ_mem (chZ t) eZ (fun i => i.1) cZ hcZ_hom φZ hcZ_val_eX rZ hrZ BZ corZ hiZ
    Vθ hVθ_zero hVθ_par σ hσ D hD (τZ_slice t) (τZ t) (hτZ_slice_supp t) (hτZ_supp t)
    (hτZ_slice_par t) (hτZ_par t) (hfin_MZ_slice t) (hfin_MZ_target t) (hlow_MZ_slice t)
    (hlow_MZ_target t) (τZ_slice_RW t) (τZ_RW t) (hτZ_slice_RW t) (hτZ_RW t) (hσ_τZ t)
    (vZ₀ t) (vZ t) (hvZ₀_supp t)
    (fun a j => bulkColumn_derivative_finite cn.1 Wdeg eW p exZ ρ hρpos hρfin hexZ_fib hexZ_mem
      (τZ_slice t) (hτZ_slice_supp t) (hτZ_slice_origin t 0 le_rfl) (hboundZ t) eZ cZ rZ hrZ
      (fun i => i.1) (fun i => Φθ (.inr ⟨i.1, t, i.2⟩) j) (vZ₀ t j) (hvZ₀_supp t j)
      (fun i => hΦZ t i j) a)
    (hfin_vZ t) (fun i => Φθ (.inr ⟨i.1, t, i.2⟩)) (fun i => ΨW (.inr ⟨i.1, t, i.2⟩)) (hΦZ t)
    (fun i => hΨW_nonneg (.inr ⟨i.1, t, i.2⟩)) (hvZ t)
  choose MZ hMZ hMZ' using hbranchZ
  -- 5. The block diagonal matrix with these blocks.
  refine ⟨nX, nZ, cX, cZ, dX, dZ, BX, BZ, corX, corZ, hcX_hom, hcZ_hom, hiX, hiZ,
    fun a => Blk(MX a, fun t => MZ t a), ?_, ?_, ?_⟩
  · intro a i j d u k z
    exact (congrArg (fun y : RW => coefW y d u k z)
      (bulkBlock_add_mul_inl (der a Φθ) Φθ _ (MX a) (fun t => MZ t a) rfl i j)).trans
        (hMX a i j d u k z)
  · intro a t i j d u k z
    exact (congrArg (fun y : RW => coefW y d u k z)
      (bulkBlock_add_mul_inr (der a Φθ) Φθ _ (MX a) (fun t => MZ t a) rfl t i j)).trans
        (hMZ t a i j d u k z)
  · intro W hW _ J a j l m n R
    have hsum := bulkBlock_sum_diagonal_mul_map (T := Fin (r - 1)) σ
      (fun b i => (if p a + p b = 1 ∧ p i = 1 then (-1 : ℤˣ) else 1) • D a (W b))
      (fun b (i : IX) => (if p a + p b = 1 ∧ (i.1 : ZMod 2) = 1 then (-1 : ℤˣ) else 1) • D a (W b))
      (fun b (i : IZ) => (if p a + p b = 1 ∧ (i.1 : ZMod 2) = 1 then (-1 : ℤˣ) else 1) • D a (W b))
      (fun _ _ => rfl) (fun _ _ => rfl) MX (fun b t => MZ t b)
    refine ⟨(hMX' W hW a j l m n).trans (Finset.sum_congr rfl fun i _ =>
      congrArg (fun c : ℂ => c • φX i) ?_), fun t => (hMZ' t W hW a j l m n).trans
        (Finset.sum_congr rfl fun i _ => congrArg (fun c : ℂ => c • φZ i) ?_)⟩
    · refine dite_congr rfl (fun hl => ?_) fun _ => rfl
      exact (congrArg (fun y : RW => sgn m i.1 * coefW y ⟨l.1, hl⟩ m l.2 n)
        (bulkBlock_add_mul_inl (der a ΨW) ΨW _ _ _ hsum i j)).symm
    · refine dite_congr rfl (fun hl => ?_) fun _ => rfl
      exact (congrArg (fun y : RW => sgn m i.1 * coefW y ⟨l.1, hl⟩ m l.2 n)
        (bulkBlock_add_mul_inr (der a ΨW) ΨW _ _ _ hsum t i j)).symm

end HodgeAtoms
