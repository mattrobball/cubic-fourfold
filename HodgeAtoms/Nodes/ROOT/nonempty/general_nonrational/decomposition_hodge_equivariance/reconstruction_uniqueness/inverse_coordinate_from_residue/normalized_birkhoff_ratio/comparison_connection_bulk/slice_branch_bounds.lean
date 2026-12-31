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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_pole_cone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.slice_bulk_ramified_repr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.slice_bulk_center_ramified_repr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.slice_branch_parity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.positive_energy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.exponent_fibers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.laurent_lower_bound
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.degrees
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.center_bound.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.center_zero
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api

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

/-- Support, parity, origin vanishing, pole bounds, finiteness, and uniform Laurent lower bounds
for the base and center slice and target bulk points. -/
@[blueprint "HodgeAtoms.slice_bulk_branch_bounds"]
theorem slice_bulk_branch_bounds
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
    let ex := masterFourierNovikovExponents X I r hr codimension g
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
    let exX (d : effectiveNumericalCurveClasses X.structureMap) : L := ((d.val, 0), 0)
    let exZ (d : effectiveNumericalCurveClasses cn.1.structureMap) : L :=
      (((ex.2.2 d).1.1, 0), (stride : ℤ) * (ex.2.2 d).2)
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
    (∀ (i : K) (d : ↥Wdeg) (n : K →₀ ℕ) (k : ℤ),
      (((U i).coeff d).coeff n).coeff k ≠ 0 →
      ((equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2 d.val
         - 2 * k + n.sum (fun α e => (e : ℤ) * (2 - Sum.elim
           (fun i : Σ q, ιX q => (i.1 : ℤ))
           (fun i : Σ q, Fin (r - 1) × ιZ q => (i.1 : ℤ) + 2 * (i.2.1.val : ℤ) + 2) α))
         = 2 - deg i)) →
    (∀ k : ℤ, k ≤ 0 → τX (((0 : N₁[X.over] × (Fin 3 → ℤ)), k) : L) 0 = 0) →
    (∀ (t : Fin (r - 1)) (k : ℤ), k ≤ 0 → τZ t (((0 : N₁[X.over] × (Fin 3 → ℤ)), k) : L) 0 = 0) →
    (∀ l m, l.1 ∉ Wdeg → τX_slice l m = 0) ∧
    (∀ l m, l.1 ∉ Wdeg → τX l m = 0) ∧
    (∀ t l m, l.1 ∉ Wdeg → τZ_slice t l m = 0) ∧
    (∀ t l m, l.1 ∉ Wdeg → τZ t l m = 0) ∧
    (∀ l m q, (τX_slice l m) q ≠ 0 → (Odd q ↔ Odd (m.sum fun i e => (e : ℤ) * deg i))) ∧
    (∀ t l m q, (τZ_slice t l m) q ≠ 0 → (Odd q ↔ Odd (m.sum fun i e => (e : ℤ) * deg i))) ∧
    (∀ k : ℤ, k ≤ 0 → τX_slice ((0 : N₁[X.over] × (Fin 3 → ℤ)), k) 0 = 0) ∧
    (∀ (t : Fin (r - 1)) (k : ℤ), k ≤ 0 → τZ_slice t ((0 : N₁[X.over] × (Fin 3 → ℤ)), k) 0 = 0) ∧
    (∀ a l m, {s : effectiveNumericalCurveClasses X.structureMap × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
      (exX s.1, 0) + s.2.1 + s.2.2.sum = (l, m) ∧
      τX_slice s.2.1.1 (s.2.1.2 + Finsupp.single a 1) ≠ 0 ∧
      ∀ y ∈ s.2.2, τX_slice y.1 y.2 ≠ 0}.Finite) ∧
    (∀ a l m, {s : effectiveNumericalCurveClasses X.structureMap × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
      (exX s.1, 0) + s.2.1 + s.2.2.sum = (l, m) ∧
      τX s.2.1.1 (s.2.1.2 + Finsupp.single a 1) ≠ 0 ∧
      ∀ y ∈ s.2.2, τX y.1 y.2 ≠ 0}.Finite) ∧
    (∀ t a l m, {s : effectiveNumericalCurveClasses cn.1.structureMap × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
      (exZ s.1, 0) + s.2.1 + s.2.2.sum = (l, m) ∧
      τZ_slice t s.2.1.1 (s.2.1.2 + Finsupp.single a 1) ≠ 0 ∧
      ∀ y ∈ s.2.2, τZ_slice t y.1 y.2 ≠ 0}.Finite) ∧
    (∀ t a l m, {s : effectiveNumericalCurveClasses cn.1.structureMap × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
      (exZ s.1, 0) + s.2.1 + s.2.2.sum = (l, m) ∧
      τZ t s.2.1.1 (s.2.1.2 + Finsupp.single a 1) ≠ 0 ∧
      ∀ y ∈ s.2.2, τZ t y.1 y.2 ≠ 0}.Finite) ∧
    (∀ a (d : Wdeg) m, ∃ low : ℤ, ∀ k < low,
      ∀ (dd : effectiveNumericalCurveClasses X.structureMap)
        (φ : L × (K →₀ ℕ)) (Λ₁ : List (L × (K →₀ ℕ))),
      (exX dd, 0) + φ + Λ₁.sum = ((d.val, k), m) →
      τX_slice φ.1 (φ.2 + Finsupp.single a 1) ≠ 0 →
      (∀ y ∈ Λ₁, τX_slice y.1 y.2 ≠ 0) → False) ∧
    (∀ a (d : Wdeg) m, ∃ low : ℤ, ∀ k < low,
      ∀ (dd : effectiveNumericalCurveClasses X.structureMap)
        (φ : L × (K →₀ ℕ)) (Λ₁ : List (L × (K →₀ ℕ))),
      (exX dd, 0) + φ + Λ₁.sum = ((d.val, k), m) →
      τX φ.1 (φ.2 + Finsupp.single a 1) ≠ 0 →
      (∀ y ∈ Λ₁, τX y.1 y.2 ≠ 0) → False) ∧
    (∀ t a (d : Wdeg) m, ∃ low : ℤ, ∀ k < low,
      ∀ (dd : effectiveNumericalCurveClasses cn.1.structureMap)
        (φ : L × (K →₀ ℕ)) (Λ₁ : List (L × (K →₀ ℕ))),
      (exZ dd, 0) + φ + Λ₁.sum = ((d.val, k), m) →
      τZ_slice t φ.1 (φ.2 + Finsupp.single a 1) ≠ 0 →
      (∀ y ∈ Λ₁, τZ_slice t y.1 y.2 ≠ 0) → False) ∧
    (∀ t a (d : Wdeg) m, ∃ low : ℤ, ∀ k < low,
      ∀ (dd : effectiveNumericalCurveClasses cn.1.structureMap)
        (φ : L × (K →₀ ℕ)) (Λ₁ : List (L × (K →₀ ℕ))),
      (exZ dd, 0) + φ + Λ₁.sum = ((d.val, k), m) →
      τZ t φ.1 (φ.2 + Finsupp.single a 1) ≠ 0 →
      (∀ y ∈ Λ₁, τZ t y.1 y.2 ≠ 0) → False) ∧
    (∃ boundX : (N₁[X.over] × (Fin 3 → ℤ)) → (K →₀ ℕ) → ℕ,
      boundX 0 0 = 0 ∧
      (∀ dd, -((boundX (exX dd).1 0 : ℕ) : ℤ) ≤ (exX dd).2) ∧
      (∀ l m k, k < -((boundX l m : ℕ) : ℤ) → τX_slice (l, k) m = 0)) ∧
    (∀ t : Fin (r - 1), ∃ boundZ : (N₁[X.over] × (Fin 3 → ℤ)) → (K →₀ ℕ) → ℕ,
      boundZ 0 0 = 0 ∧
      (∀ dd, -((boundZ (exZ dd).1 0 : ℕ) : ℤ) ≤ (exZ dd).2) ∧
      (∀ l m k, k < -((boundZ l m : ℕ) : ℤ) → τZ_slice t (l, k) m = 0)) := by
  classical
  intro K IX IZ p deg uX uZ cn maps target Wdeg eW stride ex S₀W L HX HZ φX φZ
  intro hXt V U UW hAdm0 hNsub hUW point τX τZ exX exZ sRam aExp τX_slice τZ_slice
  intro hU0 hτX_origin hτZ_origin
  have hinv_pb : ∀ x : HZ, ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv) x = x :=
    comparison_center_inv_pullback X I r hr codimension
  obtain ⟨BX_sig, -, -⟩ := exists_directSum_basis bX
  obtain ⟨BZ_sig_raw, -, -⟩ := exists_directSum_basis bZ
  let BZ_sig : Module.Basis IZ ℂ HZ := BZ_sig_raw
  have hstride_pos_nat : 0 < stride := by
    by_cases hE : Even r <;> simp [stride, hE]
  have hstride_pos : (0 : ℤ) < (stride : ℤ) := by exact_mod_cast hstride_pos_nat
  obtain ⟨hτX_slice_supp, hτX_supp, hτZ_slice_supp, hτZ_supp, hτX_slice_par, hτZ_slice_par,
      hτX_slice_origin, hτZ_slice_origin⟩ :=
    slice_bulk_branch_parity_origin X I r hr codimension g ampleW h bX bZ hUnitX hUnitZ
      frame P one hOne hP bXt hXt V U UW hAdm0 hNsub hUW hτX_origin hτZ_origin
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
  obtain ⟨ρ, hρnn, hρpos, hρfin⟩ :=
    slice_bulk_positive_energy X I r hr codimension g ampleW K
  obtain ⟨hexX_mem, hexZ_mem, -, hexX_fib, hexZ_fib, -⟩ :=
    slice_bulk_exponent_fibers X I r hr codimension g
  have hhom := finiteSliceNormalizedSeries_homogeneous X I r hr codimension g h bX bZ uX uZ N
    frame.basis one frame.degree hOne frame.homogeneous P hP bXt hXt ampleW
  let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
  let sliceDeg : K → ℤ := Sum.elim (fun i : Σ q, ιX q => (i.1 : ℤ))
    (fun i : Σ q, Fin (r - 1) × ιZ q => (i.1 : ℤ) + 2 * (i.2.1.val : ℤ) + 2)
  -- Degree-homogeneity bound `Nbound`
  let monoW : (N₁[X.over] × (Fin 3 → ℤ)) → (K →₀ ℕ) → ℤ :=
    fun l m => lat.1.2.2.2 l + m.sum (fun α e => (e : ℤ) * (2 - sliceDeg α))
  let Nbound : (N₁[X.over] × (Fin 3 → ℤ)) → (K →₀ ℕ) → ℕ :=
    fun l m => (∑ i : K, Int.natAbs ((stride : ℤ) * (monoW l m - (2 - deg i)))) +
               (∑ i : K, Int.natAbs ((stride : ℤ) * (monoW l m - (2 - sliceDeg i)))) + stride + 1
  have hNbound_of_eq : ∀ (l : N₁[X.over] × (Fin 3 → ℤ)) (m : K →₀ ℕ) (k : ℤ) (i : K),
      (stride : ℤ) ∣ k →
      (lat.1.2.2.2 l - 2 * (k / stride) + m.sum (fun α e => (e : ℤ) * (2 - sliceDeg α)) = 2 - deg i) →
      -((Nbound l m : ℕ) : ℤ) ≤ k := by
    intro l m k i hdiv h1
    have h2j : 2 * (k / stride) = monoW l m - (2 - deg i) := by dsimp only [monoW]; linarith
    have hk : 2 * k = (stride : ℤ) * (monoW l m - (2 - deg i)) := by
      calc 2 * k = 2 * ((stride : ℤ) * (k / stride)) := by rw [Int.mul_ediv_cancel' hdiv]
        _ = (stride : ℤ) * (2 * (k / stride)) := by ring
        _ = (stride : ℤ) * (monoW l m - (2 - deg i)) := by rw [h2j]
    have hle : Int.natAbs ((stride : ℤ) * (monoW l m - (2 - deg i))) ≤
        ∑ j : K, Int.natAbs ((stride : ℤ) * (monoW l m - (2 - deg j))) :=
      Finset.single_le_sum (f := fun j : K => Int.natAbs ((stride : ℤ) * (monoW l m - (2 - deg j))))
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have hneg : -((Int.natAbs ((stride : ℤ) * (monoW l m - (2 - deg i))) : ℕ) : ℤ) ≤
        (stride : ℤ) * (monoW l m - (2 - deg i)) := by
      rcases Int.natAbs_eq ((stride : ℤ) * (monoW l m - (2 - deg i))) with h | h <;> omega
    dsimp only [Nbound]; omega
  -- Generic finiteness helper from pole cone
  have hfin_of_pole_cone :
      ∀ (Y : SmoothProjectiveComplexVariety)
        (v_nz : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (_ : v_nz ≠ 0)
        (ex' : effectiveNumericalCurveClasses Y.structureMap → L)
        (bound' : (N₁[X.over] × (Fin 3 → ℤ)) → (K →₀ ℕ) → ℕ),
        bound' 0 0 = 0 →
        (∀ x : L, {dd : effectiveNumericalCurveClasses Y.structureMap | ex' dd = x}.Finite) →
        (∀ dd, (ex' dd).1 ∈ Wdeg) →
        (∀ dd, -((bound' (ex' dd).1 0 : ℕ) : ℤ) ≤ (ex' dd).2) →
        ∀ (τ' : L → (K →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ),
        (∀ l m, l.1 ∉ Wdeg → τ' l m = 0) →
        (∀ l m k, k < -((bound' l m : ℕ) : ℤ) → τ' (l, k) m = 0) →
        τ' (0, 0) 0 = 0 →
        ∀ a l m, {s : effectiveNumericalCurveClasses Y.structureMap × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
          (ex' s.1, 0) + s.2.1 + s.2.2.sum = (l, m) ∧
          τ' s.2.1.1 (s.2.1.2 + Finsupp.single a 1) ≠ 0 ∧
          ∀ y ∈ s.2.2, τ' y.1 y.2 ≠ 0}.Finite := by
    intro Y v_nz hv_nz ex' bound' hb0 hexFib hexMem hexLow τ' hτs hτl hτo a l m
    let v0 : L → (K →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :=
      fun l' m' => if l' = 0 ∧ m' = 0 then Polynomial.C v_nz else 0
    have hbase := finite_admissible_of_pole_cone (Y := Y) (Λ := N₁[X.over] × (Fin 3 → ℤ)) (J := K)
      ex' Wdeg ρ hρpos hρfin bound' hb0 hexFib hexMem hexLow τ' hτs hτl hτo v0
      (fun l' m' hl' => by dsimp only [v0]; rw [ite_eq_right (fun hc => hl' (by rw [hc.1]; exact Wdeg.zero_mem))])
      (fun _ _ => ⟨0, fun k hk => by
        dsimp only [v0]
        rw [ite_eq_right (fun hc => by
          have hk0 : k = 0 := congrArg Prod.snd hc.1
          omega)]⟩)
      l (m + Finsupp.single a 1)
    let f : effectiveNumericalCurveClasses Y.structureMap × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) →
        effectiveNumericalCurveClasses Y.structureMap × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) :=
      fun s => (s.1, (0, 0), (s.2.1.1, s.2.1.2 + Finsupp.single a 1) :: s.2.2)
    refine Set.Finite.of_finite_image (f := f) (hbase.subset ?_) ?_
    · rintro _ ⟨s, ⟨hsum, h1, h2⟩, rfl⟩
      refine ⟨by dsimp only [v0]; rw [ite_eq_left ⟨rfl, rfl⟩]; exact Polynomial.C_ne_zero.mpr hv_nz, ?_, ?_⟩
      · intro y hy; rcases List.mem_cons.mp hy with rfl | hy'; exacts [h1, h2 y hy']
      · dsimp only [f]
        rw [show ((0 : L), (0 : K →₀ ℕ)) = 0 from rfl, add_zero, List.sum_cons]
        have h1 : ex' s.1 + s.2.1.1 + s.2.2.sum.1 = l := congrArg Prod.fst hsum
        have h2 : (0 : K →₀ ℕ) + s.2.1.2 + s.2.2.sum.2 = m := congrArg Prod.snd hsum
        refine Prod.ext ?_ ?_
        · change ex' s.1 + (s.2.1.1 + s.2.2.sum.1) = l
          rw [← add_assoc]; exact h1
        · change (0 : K →₀ ℕ) + (s.2.1.2 + Finsupp.single a 1 + s.2.2.sum.2) = m + Finsupp.single a 1
          rw [zero_add] at h2 ⊢
          rw [add_right_comm, h2]
    · intro s1 _ s2 _ h
      have h1 := congrArg Prod.fst h
      have hL := List.cons.inj (congrArg (fun x => x.2.2) h)
      exact Prod.ext h1 (Prod.ext (Prod.ext (Prod.mk.inj hL.1).1 (add_right_cancel (Prod.mk.inj hL.1).2)) hL.2)
  -- Bounds for X
  let boundX (l : N₁[X.over] × (Fin 3 → ℤ)) (m : K →₀ ℕ) : ℕ := if l = 0 ∧ m = 0 then 0 else Nbound l m
  have hτX_slice_low : ∀ l m k, k < -((boundX l m : ℕ) : ℤ) → τX_slice (l, k) m = 0 := by
    intro l m k hk
    by_cases h0 : l = 0 ∧ m = 0
    · rw [h0.1, h0.2]; exact hτX_slice_origin k (by dsimp only [boundX] at hk; rw [ite_eq_left h0] at hk; omega)
    · by_cases hl : l ∈ Wdeg
      · refine DirectSum.ext fun q => (bX q).repr.injective (Finsupp.ext fun i2 => ?_)
        rw [DirectSum.zero_apply, map_zero, Finsupp.zero_apply, ← hτX_slice_repr ⟨q, i2⟩ ⟨l, hl⟩ m k]
        by_cases hdiv : (stride : ℤ) ∣ k
        · rw [if_pos hdiv]
          by_contra hne
          have hdeg_eq : lat.1.2.2.2 l - 2 * (k / stride) + m.sum (fun α e => (e : ℤ) * (2 - sliceDeg α)) =
              2 - deg (.inl ⟨q, i2⟩) := by
            by_contra hne'; exact hne (hhom.2.1 ⟨q, i2⟩ ⟨l, hl⟩ m (k / stride) hne')
          have hge := hNbound_of_eq l m k (.inl ⟨q, i2⟩) hdiv hdeg_eq
          dsimp only [boundX] at hk; rw [ite_eq_right h0] at hk; omega
        · rw [if_neg hdiv]
      · exact hτX_slice_supp _ _ hl
  have hτX_low : ∀ l m k, k < -((boundX l m : ℕ) : ℤ) → τX (l, k) m = 0 := by
    intro l m k hk
    by_cases h0 : l = 0 ∧ m = 0
    · rw [h0.1, h0.2]; exact hτX_origin k (by dsimp only [boundX] at hk; rw [ite_eq_left h0] at hk; omega)
    · by_cases hl : l ∈ Wdeg
      · dsimp only [τX]; refine Finset.sum_eq_zero fun i _ => ?_
        have hp0 : point (.inl i) (l, k) m = 0 := by
          dsimp only [point]; rw [dite_eq_left hl, hUW (.inl i) ⟨l, hl⟩ m k]
          by_cases hdiv : (stride : ℤ) ∣ k
          · rw [if_pos hdiv]
            by_contra hne
            have hge := hNbound_of_eq l m k (.inl i) hdiv (hU0 (.inl i) ⟨l, hl⟩ m (k / stride) hne)
            dsimp only [boundX] at hk; rw [ite_eq_right h0] at hk; omega
          · rw [if_neg hdiv]
        rw [hp0, zero_smul]
      · exact hτX_supp _ _ hl
  -- Bounds for Z
  have hexZ_fst : ∀ dd, (exZ dd).1 = (ex.2.2 dd).1 := fun dd =>
    Prod.ext rfl (by
      have h := congrArg Prod.snd (masterFourierNovikovExponents_center_fst_apply X I r hr codimension g dd)
      simpa using h.symm)
  have hZ_bounds : ∀ t : Fin (r - 1),
      (∃ boundZ : (N₁[X.over] × (Fin 3 → ℤ)) → (K →₀ ℕ) → ℕ,
        boundZ 0 0 = 0 ∧
        (∀ dd, -((boundZ (exZ dd).1 0 : ℕ) : ℤ) ≤ (exZ dd).2) ∧
        (∀ l m k, k < -((boundZ l m : ℕ) : ℤ) → τZ_slice t (l, k) m = 0) ∧
        (∀ l m k, k < -((boundZ l m : ℕ) : ℤ) → τZ t (l, k) m = 0)) := by
    intro t
    obtain ⟨boundC, -, -, -, hCex, -⟩ :=
      geometricFourierUnitFactorization_center_bound X I r hr codimension g N
        frame.basis one frame.degree P hP t
    let boundZ (l : N₁[X.over] × (Fin 3 → ℤ)) (m : K →₀ ℕ) : ℕ :=
      if l = 0 ∧ m = 0 then 0 else max (Nbound l m) (if m = 0 then stride * boundC l 0 else 0)
    refine ⟨boundZ, by simp [boundZ], ?_, ?_, ?_⟩
    · intro dd
      by_cases h0 : (exZ dd).1 = 0
      · have hdd0 : dd = 0 :=
          (masterFourierNovikovExponents_center_eq_zero X I r hr codimension g).2 dd (by rw [← hexZ_fst]; exact h0)
        subst hdd0
        have hq0 : (exZ 0).2 = 0 := by
          dsimp only [exZ]
          rw [congrArg Prod.snd (masterFourierNovikovExponents_center_eq_zero X I r hr codimension g).1]; simp
        rw [hq0]; omega
      · have hb : boundZ (exZ dd).1 0 = max (Nbound (exZ dd).1 0) (stride * boundC (exZ dd).1 0) := by
          dsimp only [boundZ]; rw [ite_eq_right (fun hc => h0 hc.1), ite_eq_left rfl]
        rw [hb]
        have hC := hCex dd; rw [← hexZ_fst dd] at hC
        have hmul := Int.mul_le_mul_of_nonneg_left hC (le_of_lt hstride_pos)
        have hmax : ((stride * boundC (exZ dd).1 0 : ℕ) : ℤ) ≤
            ((max (Nbound (exZ dd).1 0) (stride * boundC (exZ dd).1 0) : ℕ) : ℤ) := by
          exact_mod_cast Nat.le_max_right _ _
        change -((max (Nbound (exZ dd).1 0) (stride * boundC (exZ dd).1 0) : ℕ) : ℤ) ≤ (stride : ℤ) * (ex.2.2 dd).2
        push_cast at hmul hmax ⊢; linarith
    · intro l m k hk
      by_cases h0 : l = 0 ∧ m = 0
      · rw [h0.1, h0.2]; exact hτZ_slice_origin t k (by dsimp only [boundZ] at hk; rw [ite_eq_left h0] at hk; omega)
      · by_cases hl : l ∈ Wdeg
        · have hkN : k < -((Nbound l m : ℕ) : ℤ) := by
            dsimp only [boundZ] at hk; rw [ite_eq_right h0] at hk
            have : (Nbound l m : ℤ) ≤ (max (Nbound l m) (if m = 0 then stride * boundC l 0 else 0) : ℕ) := by
              exact_mod_cast Nat.le_max_left _ _
            linarith
          refine DirectSum.ext fun q => (bZ q).repr.injective (Finsupp.ext fun i2 => ?_)
          have hzero_rhs : (bZ q).repr ((0 : HZ) q) i2 = 0 := by
            change (bZ q).repr 0 i2 = 0
            exact congrArg (fun f => f i2) (map_zero (bZ q).repr)
          rw [hzero_rhs, ← hinv_pb (τZ_slice t (l, k) m)]
          have hrep : (if (stride : ℤ) ∣ k then (((maps.2.2 t ⟨q, i2⟩).coeff ⟨l, hl⟩).coeff m).coeff (k / stride) else 0) =
              (bZ q).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
                (τZ_slice t (l, k) m)) q) i2 +
              (if (⟨l, hl⟩ : Wdeg) = 0 ∧ k = 0 ∧ m = 0 then
                (bZ q).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
                  (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
                    (masterCenterBranchShift X I r hr codimension t))) q) i2 else 0) -
              (if (⟨l, hl⟩ : Wdeg) = 0 ∧ k = -(stride : ℤ) ∧ m = 0 then
                (bZ q).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
                  ((((r - 1 : ℕ) : ℂ) * lambdaPhase r t.val) • (1 : HZ))) q) i2 else 0) :=
            hτZ_slice_repr t ⟨q, i2⟩ ⟨l, hl⟩ m k
          have hnot0 : ¬ ((⟨l, hl⟩ : Wdeg) = 0 ∧ k = 0 ∧ m = 0) := fun hc => h0 ⟨congrArg Subtype.val hc.1, hc.2.2⟩
          have hnot1 : ¬ ((⟨l, hl⟩ : Wdeg) = 0 ∧ k = -(stride : ℤ) ∧ m = 0) :=
            fun hc => h0 ⟨congrArg Subtype.val hc.1, hc.2.2⟩
          rw [if_neg hnot0, if_neg hnot1, add_zero, sub_zero] at hrep
          refine hrep.symm.trans ?_
          by_cases hdiv : (stride : ℤ) ∣ k
          · rw [if_pos hdiv]
            by_contra hne
            have hdeg_eq : lat.1.2.2.2 l - 2 * (k / stride) + m.sum (fun α e => (e : ℤ) * (2 - sliceDeg α)) =
                2 - deg (.inr ⟨q, t, i2⟩) := by
              by_contra hne'; exact hne (hhom.2.2 t ⟨q, i2⟩ ⟨l, hl⟩ m (k / stride) hne')
            have hge := hNbound_of_eq l m k (.inr ⟨q, t, i2⟩) hdiv hdeg_eq
            omega
          · rw [if_neg hdiv]
        · exact hτZ_slice_supp t _ _ hl
    · intro l m k hk
      by_cases h0 : l = 0 ∧ m = 0
      · rw [h0.1, h0.2]; exact hτZ_origin t k (by dsimp only [boundZ] at hk; rw [ite_eq_left h0] at hk; omega)
      · by_cases hl : l ∈ Wdeg
        · have hkN : k < -((Nbound l m : ℕ) : ℤ) := by
            dsimp only [boundZ] at hk; rw [ite_eq_right h0] at hk
            have : (Nbound l m : ℤ) ≤ (max (Nbound l m) (if m = 0 then stride * boundC l 0 else 0) : ℕ) := by
              exact_mod_cast Nat.le_max_left _ _
            linarith
          dsimp only [τZ]
          have h1 : (∑ i : IZ, point (.inr ⟨i.1, t, i.2⟩) (l, k) m • φZ i) = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            have hp0 : point (.inr ⟨i.1, t, i.2⟩) (l, k) m = 0 := by
              dsimp only [point]; rw [dite_eq_left hl, hUW (.inr ⟨i.1, t, i.2⟩) ⟨l, hl⟩ m k]
              by_cases hdiv : (stride : ℤ) ∣ k
              · rw [if_pos hdiv]
                by_contra hne
                have hge := hNbound_of_eq l m k (.inr ⟨i.1, t, i.2⟩) hdiv
                  (hU0 (.inr ⟨i.1, t, i.2⟩) ⟨l, hl⟩ m (k / stride) hne)
                omega
              · rw [if_neg hdiv]
            rw [hp0, zero_smul]
          have h2 : ¬ (((l, k) : L) = (0, -(stride : ℤ)) ∧ m = 0) :=
            fun hc => h0 ⟨congrArg Prod.fst hc.1, hc.2⟩
          have h3 : ¬ (((l, k) : L) = 0 ∧ m = 0) := fun hc => h0 ⟨congrArg Prod.fst hc.1, hc.2⟩
          rw [h1, ite_eq_right h2, ite_eq_right h3]; simp
        · exact hτZ_supp t _ _ hl
  refine ⟨hτX_slice_supp, hτX_supp, hτZ_slice_supp, hτZ_supp, hτX_slice_par, hτZ_slice_par,
    hτX_slice_origin, hτZ_slice_origin, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hfin_of_pole_cone X (BX_sig ⟨0, hUnitX.choose⟩) (BX_sig.ne_zero _) exX boundX (by simp [boundX]) hexX_fib hexX_mem
      (fun dd => by change -((boundX (exX dd).1 0 : ℕ) : ℤ) ≤ 0; omega)
      τX_slice hτX_slice_supp hτX_slice_low (hτX_slice_origin 0 le_rfl)
  · exact hfin_of_pole_cone X (BX_sig ⟨0, hUnitX.choose⟩) (BX_sig.ne_zero _) exX boundX (by simp [boundX]) hexX_fib hexX_mem
      (fun dd => by change -((boundX (exX dd).1 0 : ℕ) : ℤ) ≤ 0; omega)
      τX hτX_supp hτX_low (hτX_origin 0 le_rfl)
  · intro t; obtain ⟨boundZ, hb0, hexZ_low, hτZ_slice_low, -⟩ := hZ_bounds t
    exact hfin_of_pole_cone cn.1 (BZ_sig ⟨0, hUnitZ.choose⟩) (BZ_sig.ne_zero _) exZ boundZ hb0 hexZ_fib hexZ_mem hexZ_low
      (τZ_slice t) (hτZ_slice_supp t) hτZ_slice_low (hτZ_slice_origin t 0 le_rfl)
  · intro t; obtain ⟨boundZ, hb0, hexZ_low, -, hτZ_low⟩ := hZ_bounds t
    exact hfin_of_pole_cone cn.1 (BZ_sig ⟨0, hUnitZ.choose⟩) (BZ_sig.ne_zero _) exZ boundZ hb0 hexZ_fib hexZ_mem hexZ_low
      (τZ t) (hτZ_supp t) hτZ_low (hτZ_origin t 0 le_rfl)
  · exact slice_bulk_laurent_lower_bound Wdeg ρ hρnn hρpos hρfin X exX τX_slice boundX
      hexX_mem (fun dd => by change -((boundX (exX dd).1 0 : ℕ) : ℤ) ≤ 0; omega)
      hτX_slice_supp hτX_slice_low hτX_slice_origin
  · exact slice_bulk_laurent_lower_bound Wdeg ρ hρnn hρpos hρfin X exX τX boundX
      hexX_mem (fun dd => by change -((boundX (exX dd).1 0 : ℕ) : ℤ) ≤ 0; omega)
      hτX_supp hτX_low hτX_origin
  · intro t; obtain ⟨boundZ, -, hexZ_low, hτZ_slice_low, -⟩ := hZ_bounds t
    exact slice_bulk_laurent_lower_bound Wdeg ρ hρnn hρpos hρfin cn.1 exZ (τZ_slice t) boundZ
      hexZ_mem hexZ_low (hτZ_slice_supp t) hτZ_slice_low (hτZ_slice_origin t)
  · intro t; obtain ⟨boundZ, -, hexZ_low, -, hτZ_low⟩ := hZ_bounds t
    exact slice_bulk_laurent_lower_bound Wdeg ρ hρnn hρpos hρfin cn.1 exZ (τZ t) boundZ
      hexZ_mem hexZ_low (hτZ_supp t) hτZ_low (hτZ_origin t)
  · exact ⟨boundX, by simp [boundX], fun dd => by change -((boundX (exX dd).1 0 : ℕ) : ℤ) ≤ 0; omega,
      hτX_slice_low⟩
  · intro t; obtain ⟨boundZ, hb0, hexZ_low, hτZ_slice_low, -⟩ := hZ_bounds t
    exact ⟨boundZ, hb0, hexZ_low, hτZ_slice_low⟩

end HodgeAtoms
