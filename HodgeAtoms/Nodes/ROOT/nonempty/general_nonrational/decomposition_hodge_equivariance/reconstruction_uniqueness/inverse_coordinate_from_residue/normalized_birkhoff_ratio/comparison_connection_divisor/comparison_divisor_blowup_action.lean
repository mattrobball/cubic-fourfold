module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.euler_weight_op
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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.bulk_star_matrix
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.exponent_fibers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.blowup_product_bound
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.finite_bulk_derivative_terms
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.right_conv_reading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_divisor.blowup_divisor_bounds
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_divisor.blowup_target_bounds
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_divisor.finite_divisor_derivative_terms
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_divisor.divisor_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_divisor.divisor_star_matrix
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_divisor.divisor_star_matrix_chain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.regular_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_origin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.source_comparison.cohomology_bases
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.center_fourier_columns.center_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.iritani_blowup_initial_classes_exists
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.homogeneous_basis_inputs
import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes.degree
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.quantum.right_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.signed_unit
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.support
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

@[blueprint "HodgeAtoms.comparison_divisor_blowup_action"]
theorem comparison_divisor_blowup_action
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
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : IsLocallyNoetherian X.over.left := inferInstanceAs (IsLocallyNoetherian X.scheme)
    letI : IsProjective X.over.hom := X.projective
    letI : LocallyOfFiniteType (X.over.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType X.structureMap)
    letI : SecondCountableTopology (ComplexPoint X.over) := ComplexPoint.secondCountableTopology X.over
    let chow := (cycleClass (X := X.over.left) (k := 1)).comp
      (AddSubgroup.inclusion (show oneCycleGroup X.over.left ≤ cyclesOfDimension X.over.left 1 from
        fun _ hZ => mem_cyclesOfDimension_iff.mpr
          (fun x hx => mem_pointsOfDimension.mpr ⟨1, hZ x hx, rfl⟩)))
    let rationalize := (TensorProduct.mk ℤ ℚ _ 1).toAddMonoidHom
    let cl := (projectiveCycleClass X.over 1).toAddMonoidHom.comp (rationalize.comp chow)
    let mk := QuotientAddGroup.mk' (⨅ L, (oneCyclePairing X.over.hom L).ker)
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
    ∀ (ξ : Hℂ (TopCat.of (ComplexPoint X.over)) 2) (χ : N₁[X.over] →+ ℂ),
    (∀ β, χ (mk β) = mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint X.over)) 2 ξ (cl β)) →
    ∀ wt : L →+ ℂ, (∀ l, wt ((l, 0), 0) = χ l) → (∀ k, wt (0, k) = 0) →
      (∀ k, wt ((0, Pi.single 2 k), 0) = 0) →
    let ξX : HX := DirectSum.of _ 2 ξ
    let ξY : HY := ordinaryCohomologyPullback ℂ (Point.continuousMap
      (Over.homMk I.blowUpπ rfl : Xt.over ⟶ X.over)) ξX
    let ξZ : HZ := ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
      (ordinaryCohomologyPullback ℂ (Point.continuousMap
        (Over.homMk I.subschemeι rfl : Z[X.over,I] ⟶ X.over)) ξX)
    ∀ curveWt : Wdeg →+ ℂ, (∀ d, curveWt d = wt (d.val,0)) →
    let coeffEmb : ℂ →+* A∞ :=
      (HahnSeries.C : LaurentPolynomial ℂ →+* A∞).comp (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ)
    let DcurveWt := eulerWeightOp p eW coeffEmb (curveWt.comp (AddMonoidHom.fst _ (K →₀ ℕ)))
    let E (M : Matrix K K RW) : Matrix K K RW :=
      fun i j => (HahnSeries.single (0 : ℤ) (LaurentPolynomial.T 1) : A∞) • DcurveWt (M i j)
    ∃ MD : Matrix K K RW,
    (∀ i j d u k z, coefW ((E Aθ + MD * Aθ) i j) d u k z =
      if 0 ≤ z then sgn u (Sum.elim (fun a => a.1) (fun a => a.1) i) *
        bXt.repr ((divisorVPrime Xt deg exY (fun _ => 1) cY dY BY corY wt ξY τY_slice
          (vY₀ j) (d.val,k) u).coeff z.toNat) i else 0) ∧
    ∀ W : K → RW, (∀ i d m, ((W i).coeff d).coeff m =
      HahnSeries.mapRingHom (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ)
        (((Vθ i).coeff d).coeff m)) →
    (∀ i j d m, ((ΨW i j).coeff d).coeff m ≠ 0 →
      (TauCeti.oddDegree p m : ZMod 2) = p i + p j) →
    let J (a : K) : Matrix K K RW := Matrix.diagonal fun i =>
      (if p a = 1 ∧ p i = 1 then (-1 : ℤˣ) else 1) • DcurveWt (W a)
    ∀ j l m n,
      let R := ΨW * (MD.map σ + ∑ b, J b * (M b).map σ)
      let w := divisorVPrime Xt deg exY (fun _ => 1) cY dY BY corY wt ξY τY (unitColumn j)
      (imageX w l m).coeff n = readX R j l m n ∧
      ∀ t, (imageZ t w l m).coeff n = readZ R t j l m n := by
  intro K IX IZ p deg uX uZ Xt cn maps target Wdeg eW stride ex S₀W RW coefW sgn L
    HX HY HZ φX φZ hbXt
    A B C Aθ Φθ ΨW Tθ Vθ hcols _hTθ _hinvTθ hAθ hΦθX hΦθZ hAθ_unit hΨW
    chow rationalize cl mk V U UW _hinvU _hU _hUW
    point τY τX τZ entry vX vZ hvX hvZ sign imageX imageZ unitColumn
    exY exX exZ chZ sRam aExp τY_slice τX_slice τZ_slice vY₀ vX₀ vZ₀
    D hD der read readX readZ σ hσ hVθ0 hVθpar τY_slice_RW τY_RW hτY_slice_RW hτY_RW hσ_τ
  let Λ := N₁[X.over] × (Fin 3 → ℤ)
  let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
  -- 1. Energy, parity, and reindexed homogeneous blowup basis `cY`.
  have hen := masterEffectiveEnergy_pos_and_finite X.over I r hr codimension
    ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g ampleW
  have hpos_eW := hen.1
  have hfin_eW := hen.2
  have hp_iff : ∀ i : K, Odd (deg i) ↔ p i = 1 := fun i => by
    cases i with
    | inl a =>
      change Odd (a.1 : ℤ) ↔ (a.1 : ZMod 2) = 1
      rw [Int.odd_natCast, ZMod.natCast_eq_one_iff_odd]
    | inr a =>
      change Odd (a.1 : ℤ) ↔ (a.1 : ZMod 2) = 1
      rw [Int.odd_natCast, ZMod.natCast_eq_one_iff_odd]
  let eK : K ≃ Fin (Fintype.card K) := Fintype.equivFin K
  let nY : ℕ := Fintype.card K
  let cY : Module.Basis (Fin nY) ℂ HY := bXt.reindex eK
  let dY : Fin nY → ℕ := fun o => Sum.elim (fun a => a.1) (fun a => 2 * a.2.1.val + a.1 + 2) (eK.symm o)
  have hdY_par : ∀ i : K, (dY (eK i) : ZMod 2) = p i := fun i => by
    dsimp only [dY]; rw [Equiv.symm_apply_apply]
    cases i with
    | inl a => rfl
    | inr a =>
      change ((2 * a.2.1.val + a.1 + 2 : ℕ) : ZMod 2) = (a.1 : ZMod 2)
      push_cast
      have h2z : (2 : ZMod 2) = 0 := by decide
      rw [h2z]; ring
  have hsgn_dY : ∀ (u : K →₀ ℕ) (i : K),
      sgn u (dY (eK i)) = sgn u (Sum.elim (fun a => a.1) (fun a => a.1) i) := fun u i => by
    dsimp only [sgn, dY]; rw [Equiv.symm_apply_apply]
    cases i with
    | inl a => rfl
    | inr a =>
      change (-1 : ℂ) ^ (TauCeti.oddDegree p u * (2 * a.2.1.val + a.1 + 2)) =
        (-1 : ℂ) ^ (TauCeti.oddDegree p u * a.1)
      have hexp : TauCeti.oddDegree p u * (2 * a.2.1.val + a.1 + 2) =
          TauCeti.oddDegree p u * a.1 + 2 * (TauCeti.oddDegree p u * (a.2.1.val + 1)) := by ring
      rw [hexp, pow_add,
        show (-1 : ℂ) ^ (2 * (TauCeti.oddDegree p u * (a.2.1.val + 1))) = 1 by
          rw [pow_mul, neg_one_sq, one_pow], mul_one]
  have hcY : ∀ o : Fin nY, ∃ x, cY o = DirectSum.of _ (dY o) x := by
    intro o
    refine ⟨(cY o) (dY o), DFinsupp.ext fun q => ?_⟩
    by_cases hq : q = dY o
    · subst hq; rw [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ hq, Module.Basis.reindex_apply bXt eK o, hbXt (eK.symm o)]
      exact finiteSliceKirwanClasses_component X I r hr codimension g h bX bZ uX uZ (eK.symm o) q hq
  refine (exists_homogeneous_basis_inputs Xt).elim fun _ h₁ => ?_
  refine h₁.elim fun _ h₂ => ?_
  refine h₂.elim fun _ h₃ => ?_
  refine h₃.2.elim fun BY h₄ => ?_
  refine h₄.elim fun corY hInY => ?_
  -- 2. Exponent fibers, product bound, and slice bounds from `blowup_divisor_bounds`.
  have hfibs := slice_bulk_exponent_fibers X I r hr codimension g
  have hexY_mem : ∀ dd, (exY dd).1 ∈ Wdeg := hfibs.2.2.1
  have hA_bounds := comparison_divisor_blowup_column_bounds X I r hr codimension g ampleW h
    bX bZ hUnitX hUnitZ frame P bXt A B C Aθ hcols hAθ
  have hslices :=
    comparison_divisor_blowup_slice_bounds X I r hr codimension g ampleW h bX bZ hUnitX hUnitZ
      frame P one hOne hP bXt hbXt cY dY hcY BY corY hInY A hA_bounds
  refine hslices.1.elim fun Nbound hτY_slice_abs => ?_
  have hτY_slice_par := hslices.2.1
  have hfin_MY_slice := hslices.2.2.1
  have hlow_MY_slice := hslices.2.2.2.1
  have hfin_vY_base := hslices.2.2.2.2
  have hτY_slice_supp : ∀ l' u, l'.1 ∉ Wdeg → τY_slice l' u = 0 := fun l' u hl => by
    dsimp only [τY_slice]; exact ite_eq_right fun h => hl h.1
  have hτY_supp : ∀ l' u, l'.1 ∉ Wdeg → τY l' u = 0 := fun l' u hl => by
    dsimp only [τY]; exact ite_eq_right fun h0 => hl (by rw [h0]; exact Wdeg.zero_mem)
  have hτY_par : ∀ l' u q, (τY l' u) q ≠ 0 →
      (Odd q ↔ Odd (u.sum fun i e => (e : ℤ) * deg i)) := by
    intro l' u q hq
    dsimp only [τY] at hq
    have hl0 : l' = 0 := by by_contra h; exact hq (by rw [ite_eq_right h]; rfl)
    rw [ite_eq_left hl0, DFinsupp.finsetSum_apply] at hq
    obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
    have hu : u = Finsupp.single a 1 := by by_contra h; exact ha (by rw [ite_eq_right h]; rfl)
    rw [ite_eq_left hu] at ha
    have hq_eq : q = dY (eK a) := by
      by_contra hne_q; apply ha; rw [hbXt a]
      have hne' : q ≠ Sum.elim (fun x => x.1) (fun x => 2 * x.2.1.val + x.1 + 2) a := by
        simpa [dY] using hne_q
      exact finiteSliceKirwanClasses_component X I r hr codimension g h bX bZ uX uZ a q hne'
    rw [hu, Finsupp.sum_single_index (by simp), Nat.cast_one, one_mul, hq_eq,
      ← ZMod.natCast_eq_one_iff_odd, hdY_par a, hp_iff a]
  have hfin_vY_bulk : ∀ (a j : K) (l' : L) (m' : K →₀ ℕ),
      {s : effectiveNumericalCurveClasses Xt.structureMap × (L × (K →₀ ℕ)) ×
          (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
        (exY s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.sum = (l', m') ∧
        vY₀ j s.2.1.1 s.2.1.2 ≠ 0 ∧
        τY_slice s.2.2.1.1 (s.2.2.1.2 + Finsupp.single a 1) ≠ 0 ∧
        ∀ y ∈ s.2.2.2, τY_slice y.1 y.2 ≠ 0}.Finite := fun a j l' m' =>
    finite_bulk_derivative_terms exY τY_slice (vY₀ j) a l' m' (hfin_vY_base j l' (m' + Finsupp.single a 1))
  -- 3. Bulk star matrix `M` and first equation (`der a Aθ + M a * Aθ`).
  refine (exists_bulkStarMatrix Xt Wdeg eW p deg hp_iff
    exY (fun _ => 1) cY dY hcY BY corY hInY τY_slice hτY_slice_par hlow_MY_slice hfin_eW).elim fun M_fin hs => ?_
  have hM_fin_coef := hs.1
  have hM_fin_par := hs.2
  let M : K → Matrix K K RW := fun a i j => M_fin a (eK i) (eK j)
  let V_mat_A : Matrix (Fin nY) K RW := fun o j => Aθ (eK.symm o) j
  have hV_mat_A_coef : ∀ (α : Fin nY) (j : K) (d : Wdeg) (ν : K →₀ ℕ) (k z : ℤ),
      ((((V_mat_A α j).coeff d).coeff ν).coeff k).coeff z =
        if 0 ≤ z ∧ TauCeti.OddSquarefree p ν then
          ((-1 : ℂ) ^ (TauCeti.oddDegree p ν * dY α)) *
            cY.repr ((vY₀ j (d.val, k) ν).coeff z.toNat) α
        else 0 := by
    intro α j d ν k z
    by_cases hsq : TauCeti.OddSquarefree p ν
    · change coefW (Aθ (eK.symm α) j) d ν k z = _
      rw [hAθ (eK.symm α) j d ν k z]
      by_cases hz : 0 ≤ z
      · rw [ite_eq_left hz, ite_eq_left ⟨hz, hsq⟩]
        dsimp only [vY₀]; rw [dite_eq_left d.2]
        have hrepr : cY.repr ((A j d ν k).coeff z.toNat) α =
            bXt.repr ((A j d ν k).coeff z.toNat) (eK.symm α) := by
          change (bXt.reindex eK).repr _ α = _; simp
        rw [hrepr, show ((-1 : ℂ) ^ (TauCeti.oddDegree p ν * dY α)) =
          sgn ν (dY (eK (eK.symm α))) by rw [Equiv.apply_symm_apply], hsgn_dY]
      · rw [ite_eq_right hz, ite_eq_right fun h => hz h.1]
    · rw [ite_eq_right fun h => hsq h.2]
      rw [((V_mat_A α j).coeff d).coeff_eq_zero_of_not_oddSquarefree hsq,
        HahnSeries.coeff_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  have hvY₀_supp : ∀ j l' u, l'.1 ∉ Wdeg → vY₀ j l' u = 0 := fun j l' u hl => by
    dsimp only [vY₀]; exact dite_eq_right hl
  have hbulk_eq := bulkVPrime_eq_matrix_deriv_add_mul Xt Wdeg eW hpos_eW hfin_eW
    p deg hp_iff exY (fun _ => 1) cY dY hcY BY corY hInY τY_slice hτY_slice_supp
    hτY_slice_par hexY_mem hfin_MY_slice D hD M_fin hM_fin_coef hM_fin_par vY₀ hvY₀_supp V_mat_A hV_mat_A_coef
    hfin_vY_bulk
  refine ⟨nY, cY, dY, BY, corY, hcY, hInY, M, ?_, ?_⟩
  · intro a i j d u k z
    have hmat_eq : (der a Aθ + M a * Aθ) i j =
        ((show Matrix (Fin nY) K RW from fun o j' => (if p a = 1 ∧ (dY o : ZMod 2) = 1 then (-1 : ℤˣ) else 1) •
          ((HahnSeries.single (0 : ℤ) (LaurentPolynomial.T 1) : A∞) • D a (V_mat_A o j'))) +
          M_fin a * V_mat_A) (eK i) j := by
      rw [Matrix.add_apply, Matrix.add_apply]
      congr 1
      · dsimp only [der, V_mat_A]; rw [Equiv.symm_apply_apply, hdY_par i]
      · simp only [M, V_mat_A]
        exact Fintype.sum_equiv eK _ _ fun k' => by dsimp only; rw [Equiv.symm_apply_apply]
    rw [hmat_eq]
    by_cases hz : 0 ≤ z
    · rw [ite_eq_left hz]
      have hz' : z = (z.toNat : ℤ) := (Int.toNat_of_nonneg hz).symm
      conv_lhs => rw [hz']
      refine (hbulk_eq.2 a (eK i) j d u k z.toNat).trans ?_
      rw [← hsgn_dY u i]
      congr 1; change (bXt.reindex eK).repr _ (eK i) = _; simp
    · rw [ite_eq_right hz]
      exact hbulk_eq.1 a (eK i) j d u k z (lt_of_not_ge hz)
  -- 4. Divisor star matrices `MD` (slice) and `MD_target` (target), and `E Aθ + MD * Aθ`.
  intro ξ χ _hχ wt _hwt hk _haux ξX ξY ξZ curveWt hcurveWt coeffEmb DcurveWt E
  have hwt_eq : ∀ (d : Wdeg) (k : ℤ), wt (d.val, k) = curveWt d := fun d k => by
    have hsplit : ((d.val, k) : L) = (d.val, 0) + (0, k) := Prod.ext (add_zero _).symm (zero_add _).symm
    rw [hsplit, map_add, hk k, add_zero, hcurveWt d]
  have hξY_even : ∀ q : ℕ, ξY q ≠ 0 → Even q := by
    intro q hq
    have hξY_of : ξY = DirectSum.of _ 2 ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
        (k := ℂ) (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap
          (Over.homMk I.blowUpπ rfl : Xt.over ⟶ X.over))) 2).hom ξ) :=
      ordinaryCohomologyPullback_of _ 2 ξ
    rw [hξY_of] at hq
    have hq2 : q = 2 := by by_contra hne; exact hq (DirectSum.of_eq_of_ne _ _ _ hne)
    subst hq2; exact ⟨1, rfl⟩
  have hds :=  comparison_divisor_blowup_div_bounds X I r hr codimension
    g ampleW cY dY hcY BY corY hInY τY_slice Nbound hτY_slice_abs wt ξY
  have hlow_MDY_slice := hds.1
  have hfin_MDY_slice := hds.2
  have hfin_vY_div : ∀ (j : K) (l' : L) (m' : K →₀ ℕ),
      {s : effectiveNumericalCurveClasses Xt.structureMap × (L × (K →₀ ℕ)) ×
          (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
        (exY s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.sum = (l', m') ∧
        vY₀ j s.2.1.1 s.2.1.2 ≠ 0 ∧
        divisorLetterFamily wt ξY τY_slice s.2.2.1.1 s.2.2.1.2 ≠ 0 ∧
        ∀ y ∈ s.2.2.2, τY_slice y.1 y.2 ≠ 0}.Finite := by
    intro j l' m'
    exact finite_divisor_derivative_terms exY τY_slice (vY₀ j) (divisorLetterFamily wt ξY τY_slice)
      (fun l u hne hzero => by rw [divisorLetterFamily_def, hzero, smul_zero, zero_add, ite_eq_right hne])
      l' m' (hfin_vY_base j l' m')
  have htarg :=
    comparison_divisor_blowup_target_bounds X I r hr codimension g cY dY hcY BY corY hInY bXt wt ξY deg
  have hdecK : (fun a b : K => LinearOrder.toDecidableEq a b) = (inferInstance : DecidableEq K) :=
    Subsingleton.elim _ _
  try rw [hdecK] at htarg
  have hfin_MDY_target := htarg.1
  have hlow_MDY_target := htarg.2.1
  have hfin_unit_div := htarg.2.2.1
  have hwFam_supp := htarg.2.2.2
  refine (exists_divisorStarMatrix Xt Wdeg eW p deg hp_iff
    exY (fun _ => 1) cY dY hcY BY corY hInY wt ξY hξY_even τY_slice hτY_slice_par hlow_MDY_slice hfin_eW).elim fun MD_fin hs => ?_
  have hMD_fin_coef := hs.1
  refine (exists_divisorStarMatrix Xt Wdeg eW p deg hp_iff
    exY (fun _ => 1) cY dY hcY BY corY hInY wt ξY hξY_even τY hτY_par hlow_MDY_target hfin_eW).elim fun MD_target_fin hs => ?_
  have hMD_target_fin_coef := hs.1
  let MD : Matrix K K RW := fun i j => MD_fin (eK i) (eK j)
  let MD_target : Matrix K K RW := fun i j => MD_target_fin (eK i) (eK j)
  have hdiv_Aθ := divisorVPrime_eq_matrix_deriv_add_mul Xt Wdeg eW hpos_eW hfin_eW
    p deg hp_iff exY (fun _ => 1) cY dY hcY BY corY hInY wt curveWt hwt_eq ξY hξY_even
    τY_slice hτY_slice_supp hτY_slice_par hexY_mem MD_fin hMD_fin_coef vY₀ hvY₀_supp
    V_mat_A hV_mat_A_coef hfin_vY_div
  refine ⟨MD, ?_, ?_⟩
  · intro i j d u k z
    have hmat_eq : (E Aθ + MD * Aθ) i j =
        ((show Matrix (Fin nY) K RW from fun o j' => (HahnSeries.single (0 : ℤ) (LaurentPolynomial.T 1) : A∞) • DcurveWt (V_mat_A o j')) +
          MD_fin * V_mat_A) (eK i) j := by
      rw [Matrix.add_apply, Matrix.add_apply]
      congr 1
      · dsimp only [E, V_mat_A]; rw [Equiv.symm_apply_apply]
      · simp only [MD, V_mat_A]
        exact Fintype.sum_equiv eK _ _ fun k' => by dsimp only; rw [Equiv.symm_apply_apply]
    rw [hmat_eq]
    by_cases hz : 0 ≤ z
    · rw [ite_eq_left hz]
      have hz' : z = (z.toNat : ℤ) := (Int.toNat_of_nonneg hz).symm
      conv_lhs => rw [hz']
      refine (hdiv_Aθ.2 (eK i) j d u k z.toNat).trans ?_
      rw [← hsgn_dY u i]
      congr 1; change (bXt.reindex eK).repr _ (eK i) = _; simp
    · rw [ite_eq_right hz]
      exact hdiv_Aθ.1 (eK i) j d u k z (lt_of_not_ge hz)
  -- 5. Substitution chain rule, `unitColumn` evaluation, regularity of `ΨW`, and `rightConv_coeff_sum_eq`.
  intro W hW_coeff hΨW_par J
  have hchain_fin := divisorStarMatrix_subst_chain Xt Wdeg eW hpos_eW hfin_eW
    p deg hp_iff exY hexY_mem (fun _ => 1) cY dY BY corY wt curveWt hwt_eq ξY
    Vθ hVθ0 hVθpar σ hσ D hD W hW_coeff τY_slice τY hτY_slice_supp hτY_supp
    hfin_MY_slice hlow_MY_slice hfin_MDY_slice hlow_MDY_slice hfin_MDY_target
    (fun o => τY_slice_RW (eK.symm o)) (fun o => τY_RW (eK.symm o))
    (fun o d u k z => by
      change coefW (τY_slice_RW (eK.symm o)) d u k z = _
      rw [hτY_slice_RW]; congr 1 )
    (fun o d u k z => by
      change coefW (τY_RW (eK.symm o)) d u k z = _
      rw [hτY_RW]; congr 1 )
    (fun o => hσ_τ (eK.symm o))
    M_fin hM_fin_coef MD_fin MD_target_fin hMD_fin_coef hMD_target_fin_coef
  have hchain : MD.map σ + ∑ b : K, J b * (M b).map σ = MD_target := by
    refine Matrix.ext fun i j => ?_
    have hfin := congrArg (fun X : Matrix (Fin nY) (Fin nY) RW => X (eK i) (eK j)) hchain_fin
    dsimp only at hfin
    rw [Matrix.add_apply, Matrix.map_apply, Matrix.sum_apply]
    rw [Matrix.add_apply, Matrix.map_apply, Matrix.sum_apply] at hfin
    refine Eq.trans ?_ hfin
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [J]
    rw [Matrix.diagonal_mul, Matrix.diagonal_mul, hdY_par i]
    rfl
  let wFam (j : K) := divisorVPrime Xt deg exY (fun _ => 1) cY dY BY corY wt ξY τY (unitColumn j)
  have hMD_target_eq_w := divisorStarMatrix_unit Xt Wdeg eW hpos_eW hfin_eW p deg hp_iff
    exY (fun _ => 1) cY dY hcY BY corY hInY wt curveWt hwt_eq ξY hξY_even τY hτY_supp
    hτY_par hexY_mem MD_target_fin hMD_target_fin_coef unitColumn eK bXt rfl
    (fun j l m => by dsimp only [unitColumn]; split_ifs <;> rfl) hfin_unit_div
  have ha0 := IritaniFiniteSliceComparisonColumns.blowupOrigin X I r hr codimension g ampleW h
    bX bZ hUnitX hUnitZ frame one hOne P A B C hcols
  have hinit := signedBlowup_isUnit (inst := inferInstanceAs (DecidableEq (Idx(ιX,ιZ,r))))
    p eW hpos_eW hfin_eW bXt (Sum.elim (fun i => i.1) (fun i => i.1))
    (fun j k => A j 0 0 k) (fun j k => by rw [hbXt]; exact ha0 j k)
    Aθ (fun i j k z => hAθ i j 0 0 k z)
  have hΨW_nonneg : ∀ i j d m k (z : ℤ), z < 0 → coefW (ΨW i j) d m k z = 0 := by
    intro i j d m k z hneg
    have key := loopComparison_nonneg p eW hpos_eW hfin_eW Vθ Aθ Φθ ΨW
    have hdec : (fun a b : K => LinearOrder.toDecidableEq a b) =
        (inferInstanceAs (DecidableEq (Idx(ιX,ιZ,r)))) := Subsingleton.elim _ _
    rw [hdec] at key
    refine key hAθ_unit hinit.2 ?_ ?_ hΨW i j d m k z hneg
    · intro i j d m k z h
      exact (hAθ i j d m k z).trans (ite_eq_right (not_le.mpr h))
    · rintro (i | ⟨q, l, i⟩) j d m k z h
      · exact (hΦθX i j d m k z).trans (ite_eq_right (not_le.mpr h))
      · exact (hΦθZ l ⟨q, i⟩ j d m k z).trans (ite_eq_right (not_le.mpr h))

  have hMz : ∀ i j d u k z, z ≠ 0 → coefW (MD_target i j) d u k z = 0 := by
    intro i j d u k z hz
    exact (hMD_target_fin_coef (eK i) (eK j) d u k z).trans (ite_eq_right fun h => hz h.1)
  let w (i j : K) (l : L) (u : K →₀ ℕ) := bXt.repr ((wFam j l u).coeff 0) i
  have hw : ∀ i j l u, l.1 ∉ Wdeg → w i j l u = 0 := by
    intro i j l u hl
    dsimp only [w]
    exact (congrArg (fun x => bXt.repr x i) (hwFam_supp j l u hl)).trans (by simp)
  refine (exists_directSum_basis bX).elim fun bX_ds hbX => ?_
  have hbX_ds := hbX.1
  refine (exists_center_basis X I r hr codimension bZ).elim fun bZ_ds hbZ => ?_
  have hbZ_ds := hbZ.1
  intro j l m n
  dsimp only
  rw [hchain]
  constructor
  · exact rightConv_reading_mul X Wdeg eW ⟨hpos_eW, hfin_eW⟩ p deg (fun i => dY (eK i))
      hp_iff hdY_par ΨW MD_target w hw hMD_target_eq_w hMz hΨW_nonneg
      Sum.inl (fun i : IX => i.1) bX_ds φX hbX_ds (fun i => hΨW_par (.inl i)) vX hvX j l m n
  · intro t
    exact rightConv_reading_mul cn.1 Wdeg eW ⟨hpos_eW, hfin_eW⟩ p deg (fun i => dY (eK i))
      hp_iff hdY_par ΨW MD_target w hw hMD_target_eq_w hMz hΨW_nonneg
      (fun i : IZ => .inr ⟨i.1,t,i.2⟩) (fun i => i.1) bZ_ds φZ hbZ_ds
      (fun i => hΨW_par (.inr ⟨i.1,t,i.2⟩)) (vZ t) (hvZ t) j l m n

end HodgeAtoms
