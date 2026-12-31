module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.«def».iritani.coordinate_inverse
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_connection_data
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_base_map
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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.slice_bulk_ramified_repr
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.degrees
import HodgeAtoms.Nodes.«def».iritani.admissible_coordinate_inverse.api
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.origin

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
open TauCeti

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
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

/-- Support, parity, finiteness, and Laurent lower bounds for the base branch `X` in the
divisor comparison branch action. -/
@[blueprint "HodgeAtoms.divisorBranch_slice_finiteness_X"]
theorem divisorBranch_slice_finiteness_X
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
    let τX (l : L) (m : K →₀ ℕ) : HX := ∑ i, point (.inl i) l m • φX i
    let entry (i j : K) (q : ℕ) (l : L) (m : K →₀ ℕ) (n : ℕ) : ℂ :=
      if hl : l.1 ∈ Wdeg then sgn m q * coefW (ΨW i j) ⟨l.1, hl⟩ m l.2 n else 0
    ∀ (vX : K → L → (K →₀ ℕ) → Polynomial HX) (vZ : Fin (r - 1) → K → L → (K →₀ ℕ) → Polynomial HZ),
    (∀ j l m n, (vX j l m).coeff n = ∑ i : IX, entry (.inl i) j i.1 l m n • φX i) →
    (∀ t j l m n, (vZ t j l m).coeff n = ∑ i : IZ, entry (.inr ⟨i.1, t, i.2⟩) j i.1 l m n • φZ i) →
    let exX (d : effectiveNumericalCurveClasses X.structureMap) : L := ((d.val, 0), 0)
    let sRam : ℤ := (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ)
    let aExp : N₁[X.over] × (Fin 3 → ℤ) := (0, ![0, -1, 1])
    let τX_slice (l : L) (m : K →₀ ℕ) : HX :=
      if l.1 ∈ Wdeg ∧ sRam ∣ l.2 then
        finiteSliceBaseMap X I r hr codimension g h bX bZ uX uZ N frame.basis frame.degree P
          inferInstance inferInstance (l.1 + (l.2 / sRam) • aExp) m
      else 0
    let vX₀ (j : K) (l : L) (m : K →₀ ℕ) : Polynomial HX :=
      if hl : l.1 ∈ Wdeg then B j ⟨l.1, hl⟩ m l.2 else 0
    (∀ dd, (exX dd).1 ∈ Wdeg) ∧
    (∀ l m, l.1 ∉ Wdeg → τX_slice l m = 0) ∧
    (∀ l m, l.1 ∉ Wdeg → τX l m = 0) ∧
    (∀ l m q, (τX_slice l m) q ≠ 0 → (Odd q ↔ Odd (m.sum fun i e => (e : ℤ) * deg i))) ∧
    (∀ l m q, (τX l m) q ≠ 0 → (Odd q ↔ Odd (m.sum fun i e => (e : ℤ) * deg i))) ∧
    (∀ a l m, {s : effectiveNumericalCurveClasses X.structureMap × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
      (exX s.1, 0) + s.2.1 + s.2.2.sum = (l, m) ∧
      τX_slice s.2.1.1 (s.2.1.2 + Finsupp.single a 1) ≠ 0 ∧
      ∀ y ∈ s.2.2, τX_slice y.1 y.2 ≠ 0}.Finite) ∧
    (∀ a (d : Wdeg) m, ∃ low : ℤ, ∀ k < low,
      ∀ (dd : effectiveNumericalCurveClasses X.structureMap)
        (φ : L × (K →₀ ℕ)) (Λ₁ : List (L × (K →₀ ℕ))),
      (exX dd, 0) + φ + Λ₁.sum = ((d.val, k), m) →
      τX_slice φ.1 (φ.2 + Finsupp.single a 1) ≠ 0 →
      (∀ y ∈ Λ₁, τX_slice y.1 y.2 ≠ 0) → False) ∧
    (∀ j a l m, {s : effectiveNumericalCurveClasses X.structureMap × (L × (K →₀ ℕ)) × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
      (exX s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.sum = (l, m) ∧
      vX₀ j s.2.1.1 s.2.1.2 ≠ 0 ∧
      τX_slice s.2.2.1.1 (s.2.2.1.2 + Finsupp.single a 1) ≠ 0 ∧
      ∀ y ∈ s.2.2.2, τX_slice y.1 y.2 ≠ 0}.Finite) ∧
    (∀ l m, {s : effectiveNumericalCurveClasses X.structureMap × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
      (exX s.1, 0) + s.2.1 + s.2.2.sum = (l, m) ∧
      (τX_slice s.2.1.1 s.2.1.2 ≠ 0 ∨ s.2.1 = (0, 0)) ∧
      ∀ y ∈ s.2.2, τX_slice y.1 y.2 ≠ 0}.Finite) ∧
    (∀ l m, {s : effectiveNumericalCurveClasses X.structureMap × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
      (exX s.1, 0) + s.2.1 + s.2.2.sum = (l, m) ∧
      (τX s.2.1.1 s.2.1.2 ≠ 0 ∨ s.2.1 = (0, 0)) ∧
      ∀ y ∈ s.2.2, τX y.1 y.2 ≠ 0}.Finite) ∧
    (∀ (d : Wdeg) m, ∃ low : ℤ, ∀ k < low,
      ∀ (dd : effectiveNumericalCurveClasses X.structureMap)
        (φ : L × (K →₀ ℕ)) (Λ₁ : List (L × (K →₀ ℕ))),
      (exX dd, 0) + φ + Λ₁.sum = ((d.val, k), m) →
      (τX_slice φ.1 φ.2 ≠ 0 ∨ φ = (0, 0)) →
      (∀ y ∈ Λ₁, τX_slice y.1 y.2 ≠ 0) → False) ∧
    (∀ (d : Wdeg) m, ∃ low : ℤ, ∀ k < low,
      ∀ (dd : effectiveNumericalCurveClasses X.structureMap)
        (φ : L × (K →₀ ℕ)) (Λ₁ : List (L × (K →₀ ℕ))),
      (exX dd, 0) + φ + Λ₁.sum = ((d.val, k), m) →
      (τX φ.1 φ.2 ≠ 0 ∨ φ = (0, 0)) →
      (∀ y ∈ Λ₁, τX y.1 y.2 ≠ 0) → False) ∧
    (∀ j l m, {s : effectiveNumericalCurveClasses X.structureMap × (L × (K →₀ ℕ)) × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
      (exX s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.sum = (l, m) ∧
      vX₀ j s.2.1.1 s.2.1.2 ≠ 0 ∧
      (τX_slice s.2.2.1.1 s.2.2.1.2 ≠ 0 ∨ s.2.2.1 = (0, 0)) ∧
      ∀ y ∈ s.2.2.2, τX_slice y.1 y.2 ≠ 0}.Finite) ∧
    (∀ j l m, {s : effectiveNumericalCurveClasses X.structureMap × (L × (K →₀ ℕ)) × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
      (exX s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.sum = (l, m) ∧
      vX j s.2.1.1 s.2.1.2 ≠ 0 ∧
      (τX s.2.2.1.1 s.2.2.1.2 ≠ 0 ∨ s.2.2.1 = (0, 0)) ∧
      ∀ y ∈ s.2.2.2, τX y.1 y.2 ≠ 0}.Finite) := by
  intro K IX IZ p deg uX uZ cn maps target Wdeg eW stride S₀W RW coefW sgn L HX HZ φX φZ
    hXt A B C Aθ Φθ ΨW Tθ Vθ hcols hTθ hAdmθ hAθ hΦinl hΦinr hIsUnit hSubLoop
    V0 U0 UW0 hAdm0 hNsub hUW point τX entry vX vZ hvX hvZ exX sRam aExp τX_slice vX₀
  classical
  have he_pos := masterEffectiveEnergy_pos_and_finite X.over I r hr codimension
    ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g ampleW
  have horig_all := comparison_finiteness_origin X I r hr codimension g ampleX ampleW h bX bZ
    hUnitX hUnitZ frame P one hOne hP bXt hXt A B C Aθ Φθ ΨW Tθ Vθ hcols hTθ hAdmθ hAθ
    hΦinl hΦinr hIsUnit hSubLoop V0 U0 UW0 hAdm0 hNsub hUW vX vZ hvX hvZ
  obtain ⟨hU0_hom, hτX_origin, hτZ_origin, -, hτX_par, -⟩ := horig_all
  have hfin_target_all := comparison_finiteness_fin X I r hr codimension g ampleX ampleW h bX bZ
    hUnitX hUnitZ frame P one hOne hP bXt hXt A B C Aθ Φθ ΨW Tθ Vθ hcols hTθ hAdmθ hAθ
    hΦinl hΦinr hIsUnit hSubLoop V0 U0 UW0 hAdm0 hNsub hUW vX vZ hvX hvZ
    hU0_hom hτX_origin hτZ_origin
  obtain ⟨-, hfin_X_target_base, -⟩ := hfin_target_all
  obtain ⟨-, hτX_slice_repr⟩ := slice_bulk_ramified_repr X I r hr codimension g ampleW h
    bX bZ hUnitX hUnitZ frame P one hOne hP bXt
  obtain ⟨ρ, hρnn, hρpos, hρfin⟩ := slice_bulk_positive_energy X I r hr codimension g ampleW K
  obtain ⟨hexX_mem, -, -, hexX_fib, -, -⟩ := slice_bulk_exponent_fibers X I r hr codimension g
  have hτX_slice_supp : ∀ l m, l.1 ∉ Wdeg → τX_slice l m = 0 := fun l m hl => by
    dsimp only [τX_slice]; rw [ite_eq_right (fun hc => hl hc.1)]
  have hτX_supp : ∀ l m, l.1 ∉ Wdeg → τX l m = 0 := fun l m hl => by
    dsimp only [τX]
    exact Finset.sum_eq_zero fun i _ => by dsimp only [point]; rw [dite_eq_right hl, zero_smul]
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
  have hτX_slice_par : ∀ l m q, (τX_slice l m) q ≠ 0 →
      (Odd q ↔ Odd (m.sum fun i e => (e : ℤ) * deg i)) := by
    intro ⟨l1, k⟩ m q hne
    have hl1 : l1 ∈ Wdeg := by by_contra h; exact hne (by rw [hτX_slice_supp _ _ h]; rfl)
    have hex_i : ∃ i2 : ιX q, (bX q).repr ((τX_slice (l1, k) m) q) i2 ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne ((bX q).repr.injective ((Finsupp.ext hall).trans (map_zero _).symm))
    obtain ⟨i2, hi2⟩ := hex_i
    rw [← hτX_slice_repr ⟨q, i2⟩ ⟨l1, hl1⟩ m k] at hi2
    have hdiv : (stride : ℤ) ∣ k := by by_contra h; exact hi2 (ite_eq_right h)
    rw [ite_eq_left hdiv] at hi2
    have hdeg_q : lat.1.2.2.2 l1 - 2 * (k / stride) + m.sum (fun α e => (e : ℤ) * (2 - sliceDeg α)) =
        2 - (q : ℤ) := by
      by_contra hne'
      exact hi2 (hhom.2.1 ⟨q, i2⟩ ⟨l1, hl1⟩ m (k / stride) hne')
    exact hodd_m_iff m q (hdeg_eq_to_par (.inl ⟨q, i2⟩) ⟨l1, hl1⟩ m (k / stride) hdeg_q)
  have hV0_zero : ∀ i, ((V0 i).coeff 0).coeff 0 = 0 :=
    fun i => ((isAdmissibleCoordinateInverse_iff p eW maps.1 V0).mp hAdm0 i).1
  have hτX_slice_origin : ∀ k : ℤ, k ≤ 0 → τX_slice (0, k) 0 = 0 := by
    intro k hk
    refine DirectSum.ext fun q => (bX q).repr.injective (Finsupp.ext fun i2 => ?_)
    have hrep : (if (stride : ℤ) ∣ k then (((maps.2.1 ⟨q, i2⟩).coeff 0).coeff 0).coeff (k / stride) else 0) =
        (bX q).repr ((τX_slice (0, k) 0) q) i2 := hτX_slice_repr ⟨q, i2⟩ 0 0 k
    rw [DirectSum.zero_apply, map_zero, Finsupp.zero_apply, ← hrep]
    have horig := novikovSuperSubstitution_origin he_pos.1 hV0_zero (hNsub (.inl ⟨q, i2⟩))
    have hτX0 := congrArg (fun x : HX => (bX q).repr (x q) i2) (hτX_origin k hk)
    have hUW0_0 : (((UW0 (.inl ⟨q, i2⟩)).coeff 0).coeff 0).coeff k = 0 := by
      dsimp only [τX] at hτX0
      rw [DirectSum.sum_apply, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single (⟨q, i2⟩ : IX)] at hτX0
      · dsimp only [φX, point] at hτX0
        rw [dite_eq_left Wdeg.zero_mem, DirectSum.smul_apply, DirectSum.of_eq_same,
          map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
          smul_eq_mul, mul_one, DirectSum.zero_apply, map_zero, Finsupp.zero_apply] at hτX0
        rw [show (⟨0, Wdeg.zero_mem⟩ : Wdeg) = 0 from Subtype.ext rfl] at hτX0
        exact hτX0
      · intro j _ hj
        dsimp only [φX]
        rw [DirectSum.smul_apply, map_smul, Finsupp.smul_apply]
        by_cases hq' : j.1 = q
        · rcases j with ⟨q', j2⟩; dsimp only at hq'; subst hq'
          have hj2 : j2 ≠ i2 := fun hc => hj (by rw [hc])
          rw [DirectSum.of_eq_same, Module.Basis.repr_self, Finsupp.single_eq_of_ne hj2.symm, smul_zero]
        · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hq'), map_zero, Finsupp.zero_apply, smul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hUW (.inl ⟨q, i2⟩) 0 0 k] at hUW0_0
    by_cases hdiv : (stride : ℤ) ∣ k
    · rw [ite_eq_left hdiv] at hUW0_0 ⊢
      exact (congrArg (fun x : LaurentSeries ℂ => x.coeff (k / stride)) horig).symm.trans hUW0_0
    · rw [ite_eq_right hdiv]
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
  let boundX (l : N₁[X.over] × (Fin 3 → ℤ)) (m : K →₀ ℕ) : ℕ := if l = 0 ∧ m = 0 then 0 else Nbound l m
  have hexX_low : ∀ dd, -((boundX (exX dd).1 0 : ℕ) : ℤ) ≤ (exX dd).2 := fun dd => by
    change -((boundX (exX dd).1 0 : ℕ) : ℤ) ≤ 0; omega
  have hτX_slice_low : ∀ l m k, k < -((boundX l m : ℕ) : ℤ) → τX_slice (l, k) m = 0 := by
    intro l m k hk
    by_cases h0 : l = 0 ∧ m = 0
    · rw [h0.1, h0.2]
      exact hτX_slice_origin k (by dsimp only [boundX] at hk; rw [ite_eq_left h0] at hk; omega)
    · by_cases hl : l ∈ Wdeg
      · refine DirectSum.ext fun q => (bX q).repr.injective (Finsupp.ext fun i2 => ?_)
        rw [DirectSum.zero_apply, map_zero, Finsupp.zero_apply, ← hτX_slice_repr ⟨q, i2⟩ ⟨l, hl⟩ m k]
        by_cases hdiv : (stride : ℤ) ∣ k
        · rw [ite_eq_left hdiv]
          by_contra hne
          have hdeg_eq : lat.1.2.2.2 l - 2 * (k / stride) + m.sum (fun α e => (e : ℤ) * (2 - sliceDeg α)) =
              2 - deg (.inl ⟨q, i2⟩) := by
            by_contra hne'; exact hne (hhom.2.1 ⟨q, i2⟩ ⟨l, hl⟩ m (k / stride) hne')
          have hge := hNbound_of_eq l m k (.inl ⟨q, i2⟩) hdiv hdeg_eq
          dsimp only [boundX] at hk; rw [ite_eq_right h0] at hk; omega
        · rw [ite_eq_right hdiv]
      · exact hτX_slice_supp _ _ hl
  have hτX_low : ∀ l m k, k < -((boundX l m : ℕ) : ℤ) → τX (l, k) m = 0 := by
    intro l m k hk
    by_cases h0 : l = 0 ∧ m = 0
    · rw [h0.1, h0.2]
      exact hτX_origin k (by dsimp only [boundX] at hk; rw [ite_eq_left h0] at hk; omega)
    · by_cases hl : l ∈ Wdeg
      · dsimp only [τX]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hp0 : point (.inl i) (l, k) m = 0 := by
          dsimp only [point]; rw [dite_eq_left hl, hUW (.inl i) ⟨l, hl⟩ m k]
          by_cases hdiv : (stride : ℤ) ∣ k
          · rw [ite_eq_left hdiv]
            by_contra hne
            have hge := hNbound_of_eq l m k (.inl i) hdiv (hU0_hom (.inl i) ⟨l, hl⟩ m (k / stride) hne)
            dsimp only [boundX] at hk; rw [ite_eq_right h0] at hk; omega
          · rw [ite_eq_right hdiv]
        rw [hp0, zero_smul]
      · exact hτX_supp _ _ hl
  have hvX₀_low : ∀ j l m, ∃ low : ℤ, ∀ k < low, vX₀ j (l, k) m = 0 := by
    intro j l m
    by_cases hl : l ∈ Wdeg
    · choose lowi hlowi using fun i : IX => laurentSeries_coeff_low (((Φθ (.inl i) j).coeff ⟨l, hl⟩).coeff m)
      refine ⟨-((∑ i : IX, Int.natAbs (lowi i) : ℕ) : ℤ), fun k hk => ?_⟩
      dsimp only [vX₀]; rw [dite_eq_left hl]
      apply AddMonoidAlgebra.ext
      refine Finsupp.ext fun n => ?_
      refine DirectSum.ext fun q => (bX q).repr.injective (Finsupp.ext fun i2 => ?_)
      change (bX q).repr (((B j ⟨l, hl⟩ m k).coeff n) q) i2 = (bX q).repr (((0 : Polynomial HX).coeff n) q) i2
      rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, DirectSum.zero_apply, map_zero, Finsupp.zero_apply]
      have hle : Int.natAbs (lowi ⟨q, i2⟩) ≤ ∑ i : IX, Int.natAbs (lowi i) :=
        Finset.single_le_sum (f := fun i : IX => Int.natAbs (lowi i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      have hki : k < lowi ⟨q, i2⟩ := by omega
      have hc0 := congrArg (fun p' : LaurentPolynomial ℂ => p'.coeff (n : ℤ)) (hlowi ⟨q, i2⟩ k hki)
      change coefW (Φθ (.inl ⟨q, i2⟩) j) ⟨l, hl⟩ m k (n : ℤ) = 0 at hc0
      rw [hΦinl ⟨q, i2⟩ j ⟨l, hl⟩ m k (n : ℤ), ite_eq_left (Int.natCast_nonneg n), Int.toNat_natCast] at hc0
      have hsgn_ne : sgn m q ≠ 0 := by dsimp only [sgn]; exact pow_ne_zero _ (by norm_num)
      exact (mul_eq_zero.mp hc0).resolve_left hsgn_ne
    · refine ⟨0, fun k _ => ?_⟩; dsimp only [vX₀]; rw [dite_eq_right hl]
  obtain ⟨iX0, _⟩ := hUnitX
  let a₀ : K := .inl ⟨0, iX0⟩
  have h1X_ne : φX ⟨0, iX0⟩ ≠ 0 := by
    intro h0
    have h1 := congrArg (fun x : HX => (bX 0).repr (x 0) iX0) h0
    dsimp only [φX] at h1
    rw [DirectSum.of_eq_same, Module.Basis.repr_self, Finsupp.single_eq_same,
      DirectSum.zero_apply, map_zero, Finsupp.zero_apply] at h1
    exact one_ne_zero h1
  have hdiv_fin_of_base : ∀ (τ' : L → (K →₀ ℕ) → HX) (v' : L → (K →₀ ℕ) → Polynomial HX) (l : L) (m : K →₀ ℕ),
      {s : effectiveNumericalCurveClasses X.structureMap × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
        v' s.2.1.1 s.2.1.2 ≠ 0 ∧ (∀ y ∈ s.2.2, τ' y.1 y.2 ≠ 0) ∧
        (exX s.1, 0) + s.2.1 + s.2.2.sum = (l, m)}.Finite →
      {s : effectiveNumericalCurveClasses X.structureMap × (L × (K →₀ ℕ)) × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
        (exX s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.sum = (l, m) ∧
        v' s.2.1.1 s.2.1.2 ≠ 0 ∧ (τ' s.2.2.1.1 s.2.2.1.2 ≠ 0 ∨ s.2.2.1 = (0, 0)) ∧
        ∀ y ∈ s.2.2.2, τ' y.1 y.2 ≠ 0}.Finite := by
    intro τ' v' l m hbase
    let S1 := {s : effectiveNumericalCurveClasses X.structureMap × (L × (K →₀ ℕ)) × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
      (exX s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.sum = (l, m) ∧
      v' s.2.1.1 s.2.1.2 ≠ 0 ∧ τ' s.2.2.1.1 s.2.2.1.2 ≠ 0 ∧ ∀ y ∈ s.2.2.2, τ' y.1 y.2 ≠ 0}
    let S2 := {s : effectiveNumericalCurveClasses X.structureMap × (L × (K →₀ ℕ)) × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
      (exX s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.sum = (l, m) ∧
      v' s.2.1.1 s.2.1.2 ≠ 0 ∧ s.2.2.1 = (0, 0) ∧ ∀ y ∈ s.2.2.2, τ' y.1 y.2 ≠ 0}
    have hS1 : S1.Finite := by
      let f1 : effectiveNumericalCurveClasses X.structureMap × (L × (K →₀ ℕ)) × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) →
          effectiveNumericalCurveClasses X.structureMap × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) :=
        fun s => (s.1, s.2.1, s.2.2.1 :: s.2.2.2)
      refine Set.Finite.of_finite_image (f := f1) (hbase.subset ?_) ?_
      · rintro _ ⟨s, ⟨hsum, hv, hφ, hΛ⟩, rfl⟩
        refine ⟨hv, fun y hy => by rcases List.mem_cons.mp hy with rfl | hy'; exacts [hφ, hΛ y hy'], ?_⟩
        dsimp only [f1]; rw [List.sum_cons, ← add_assoc]; exact hsum
      · rintro ⟨a1, b1, c1, d1⟩ _ ⟨a2, b2, c2, d2⟩ _ h; cases h; rfl
    have hS2 : S2.Finite := by
      let f2 : effectiveNumericalCurveClasses X.structureMap × (L × (K →₀ ℕ)) × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) →
          effectiveNumericalCurveClasses X.structureMap × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) :=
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
  have hlow_div_of_bulk : ∀ (τ' : L → (K →₀ ℕ) → HX)
      (_ : ∀ l m, l.1 ∉ Wdeg → τ' l m = 0)
      (_ : ∀ l m k, k < -((boundX l m : ℕ) : ℤ) → τ' (l, k) m = 0)
      (_ : ∀ k ≤ 0, τ' (0, k) 0 = 0),
      ∀ (d : Wdeg) (m : K →₀ ℕ), ∃ low : ℤ, ∀ k < low,
        ∀ (dd : effectiveNumericalCurveClasses X.structureMap)
          (φ : L × (K →₀ ℕ)) (Λ₁ : List (L × (K →₀ ℕ))),
        (exX dd, 0) + φ + Λ₁.sum = ((d.val, k), m) →
        (τ' φ.1 φ.2 ≠ 0 ∨ φ = (0, 0)) →
        (∀ y ∈ Λ₁, τ' y.1 y.2 ≠ 0) → False := by
    intro τ' hτs hτl hτo d m
    let τ_aux : L → (K →₀ ℕ) → HX := fun l m => if l = 0 ∧ m = Finsupp.single a₀ 1 then φX ⟨0, iX0⟩ else τ' l m
    have hτ_aux_s : ∀ l m, l.1 ∉ Wdeg → τ_aux l m = 0 := fun l m hl => by
      dsimp only [τ_aux]; rw [ite_eq_right (fun hc => hl (by rw [hc.1]; exact Wdeg.zero_mem))]; exact hτs l m hl
    have hτ_aux_l : ∀ l m k, k < -((boundX l m : ℕ) : ℤ) → τ_aux (l, k) m = 0 := fun l m k hk => by
      dsimp only [τ_aux]; have hk0 : k ≠ 0 := by omega
      rw [ite_eq_right (fun hc => hk0 (congrArg Prod.snd hc.1))]; exact hτl l m k hk
    have hτ_aux_o : ∀ k ≤ 0, τ_aux (0, k) 0 = 0 := fun k hk => by
      dsimp only [τ_aux]
      have hne : (0 : K →₀ ℕ) ≠ Finsupp.single a₀ 1 := fun hc => by
        have := congrArg (fun f : K →₀ ℕ => f a₀) hc; simp at this
      rw [ite_eq_right (fun hc => hne hc.2)]; exact hτo k hk
    obtain ⟨low, hlow⟩ := slice_bulk_laurent_lower_bound Wdeg ρ hρnn hρpos hρfin X exX τ_aux boundX
      hexX_mem hexX_low hτ_aux_s hτ_aux_l hτ_aux_o a₀ d m
    refine ⟨low, fun k hk dd φ Λ₁ hsum hφ hΛ => ?_⟩
    have haux_ne : ∀ y : L × (K →₀ ℕ), τ' y.1 y.2 ≠ 0 → τ_aux y.1 y.2 ≠ 0 := fun y hy => by
      dsimp only [τ_aux]; by_cases hc : y.1 = 0 ∧ y.2 = Finsupp.single a₀ 1
      · rw [ite_eq_left hc]; exact h1X_ne
      · rw [ite_eq_right hc]; exact hy
    have h0_ne : τ_aux 0 (0 + Finsupp.single a₀ 1) ≠ 0 := by
      dsimp only [τ_aux]; rw [zero_add, ite_eq_left ⟨rfl, rfl⟩]; exact h1X_ne
    rcases hφ with hφne | hφ0
    · exact hlow k hk dd (0, 0) (φ :: Λ₁)
        (by rw [show ((0 : L), (0 : K →₀ ℕ)) = 0 from rfl, add_zero, List.sum_cons, ← add_assoc]; exact hsum) h0_ne
        (fun y hy => by rcases List.mem_cons.mp hy with rfl | hy'; exacts [haux_ne _ hφne, haux_ne _ (hΛ y hy')])
    · exact hlow k hk dd (0, 0) Λ₁ (by rw [hφ0] at hsum; exact hsum) h0_ne (fun y hy => haux_ne _ (hΛ y hy))
  have hfin_X_slice_const : ∀ l m, {s : effectiveNumericalCurveClasses X.structureMap × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
      (if s.2.1.1 = 0 ∧ s.2.1.2 = 0 then (Polynomial.C (φX ⟨0, iX0⟩) : Polynomial HX) else 0) ≠ 0 ∧
      (∀ y ∈ s.2.2, τX_slice y.1 y.2 ≠ 0) ∧
      (exX s.1, 0) + s.2.1 + s.2.2.sum = (l, m)}.Finite := fun l m =>
    finite_admissible_of_pole_cone X exX Wdeg ρ hρpos hρfin boundX (by simp [boundX]) hexX_fib hexX_mem hexX_low
      τX_slice hτX_slice_supp hτX_slice_low (hτX_slice_origin 0 le_rfl)
      (fun l' m' => if l' = 0 ∧ m' = 0 then Polynomial.C (φX ⟨0, iX0⟩) else 0)
      (fun l' m' hl' => ite_eq_right (fun hc => hl' (by rw [hc.1]; exact Wdeg.zero_mem)))
      (fun _ _ => ⟨0, fun k hk => ite_eq_right (fun hc => by have hk0 : k = 0 := congrArg Prod.snd hc.1; omega)⟩) l m
  have hfin_X_target_const : ∀ l m, {s : effectiveNumericalCurveClasses X.structureMap × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
      (if s.2.1.1 = 0 ∧ s.2.1.2 = 0 then (Polynomial.C (φX ⟨0, iX0⟩) : Polynomial HX) else 0) ≠ 0 ∧
      (∀ y ∈ s.2.2, τX y.1 y.2 ≠ 0) ∧
      (exX s.1, 0) + s.2.1 + s.2.2.sum = (l, m)}.Finite := fun l m =>
    finite_admissible_of_pole_cone X exX Wdeg ρ hρpos hρfin boundX (by simp [boundX]) hexX_fib hexX_mem hexX_low
      τX hτX_supp hτX_low (hτX_origin 0 le_rfl)
      (fun l' m' => if l' = 0 ∧ m' = 0 then Polynomial.C (φX ⟨0, iX0⟩) else 0)
      (fun l' m' hl' => ite_eq_right (fun hc => hl' (by rw [hc.1]; exact Wdeg.zero_mem)))
      (fun _ _ => ⟨0, fun k hk => ite_eq_right (fun hc => by have hk0 : k = 0 := congrArg Prod.snd hc.1; omega)⟩) l m
  have hfin_X_slice_v0_base : ∀ j l m, {s : effectiveNumericalCurveClasses X.structureMap × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
      vX₀ j s.2.1.1 s.2.1.2 ≠ 0 ∧ (∀ y ∈ s.2.2, τX_slice y.1 y.2 ≠ 0) ∧
      (exX s.1, 0) + s.2.1 + s.2.2.sum = (l, m)}.Finite := fun j l m =>
    finite_admissible_of_pole_cone X exX Wdeg ρ hρpos hρfin boundX (by simp [boundX]) hexX_fib hexX_mem hexX_low
      τX_slice hτX_slice_supp hτX_slice_low (hτX_slice_origin 0 le_rfl)
      (vX₀ j) (fun l' m' hl' => by dsimp only [vX₀]; rw [dite_eq_right hl']) (hvX₀_low j) l m
  refine ⟨hexX_mem, hτX_slice_supp, hτX_supp, hτX_slice_par, hτX_par, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a l m
    have h4 := finite_bulk_derivative_terms exX τX_slice
      (fun l' m' => if l' = 0 ∧ m' = 0 then (Polynomial.C (φX ⟨0, iX0⟩) : Polynomial HX) else 0)
      a l m (hfin_X_slice_const l (m + Finsupp.single a 1))
    let ι3 : effectiveNumericalCurveClasses X.structureMap × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) →
        effectiveNumericalCurveClasses X.structureMap × (L × (K →₀ ℕ)) × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) :=
      fun s => (s.1, (0, 0), s.2.1, s.2.2)
    refine Set.Finite.of_finite_image (f := ι3) (h4.subset ?_) (by rintro ⟨a1, b1, c1⟩ _ ⟨a2, b2, c2⟩ _ h; cases h; rfl)
    rintro _ ⟨s, ⟨hsum, hφ, hΛ⟩, rfl⟩
    exact ⟨by dsimp only [ι3]; rw [show ((0 : L), (0 : K →₀ ℕ)) = 0 from rfl, add_zero]; exact hsum,
      by rw [ite_eq_left ⟨rfl, rfl⟩]; exact Polynomial.C_ne_zero.mpr h1X_ne, hφ, hΛ⟩
  · exact slice_bulk_laurent_lower_bound Wdeg ρ hρnn hρpos hρfin X exX τX_slice boundX
      hexX_mem hexX_low hτX_slice_supp hτX_slice_low hτX_slice_origin
  · exact fun j a l m => finite_bulk_derivative_terms exX τX_slice (vX₀ j) a l m
      (hfin_X_slice_v0_base j l (m + Finsupp.single a 1))
  · intro l m
    have h4 := hdiv_fin_of_base τX_slice
      (fun l' m' => if l' = 0 ∧ m' = 0 then (Polynomial.C (φX ⟨0, iX0⟩) : Polynomial HX) else 0)
      l m (hfin_X_slice_const l m)
    let ι3 : effectiveNumericalCurveClasses X.structureMap × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) →
        effectiveNumericalCurveClasses X.structureMap × (L × (K →₀ ℕ)) × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) :=
      fun s => (s.1, (0, 0), s.2.1, s.2.2)
    refine Set.Finite.of_finite_image (f := ι3) (h4.subset ?_) (by rintro ⟨a1, b1, c1⟩ _ ⟨a2, b2, c2⟩ _ h; cases h; rfl)
    rintro _ ⟨s, ⟨hsum, hφ, hΛ⟩, rfl⟩
    exact ⟨by dsimp only [ι3]; rw [show ((0 : L), (0 : K →₀ ℕ)) = 0 from rfl, add_zero]; exact hsum,
      by rw [ite_eq_left ⟨rfl, rfl⟩]; exact Polynomial.C_ne_zero.mpr h1X_ne, hφ, hΛ⟩
  · intro l m
    have h4 := hdiv_fin_of_base τX
      (fun l' m' => if l' = 0 ∧ m' = 0 then (Polynomial.C (φX ⟨0, iX0⟩) : Polynomial HX) else 0)
      l m (hfin_X_target_const l m)
    let ι3 : effectiveNumericalCurveClasses X.structureMap × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) →
        effectiveNumericalCurveClasses X.structureMap × (L × (K →₀ ℕ)) × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) :=
      fun s => (s.1, (0, 0), s.2.1, s.2.2)
    refine Set.Finite.of_finite_image (f := ι3) (h4.subset ?_) (by rintro ⟨a1, b1, c1⟩ _ ⟨a2, b2, c2⟩ _ h; cases h; rfl)
    rintro _ ⟨s, ⟨hsum, hφ, hΛ⟩, rfl⟩
    exact ⟨by dsimp only [ι3]; rw [show ((0 : L), (0 : K →₀ ℕ)) = 0 from rfl, add_zero]; exact hsum,
      by rw [ite_eq_left ⟨rfl, rfl⟩]; exact Polynomial.C_ne_zero.mpr h1X_ne, hφ, hΛ⟩
  · exact hlow_div_of_bulk τX_slice hτX_slice_supp hτX_slice_low hτX_slice_origin
  · exact hlow_div_of_bulk τX hτX_supp hτX_low hτX_origin
  · exact fun j l m => hdiv_fin_of_base τX_slice (vX₀ j) l m (hfin_X_slice_v0_base j l m)
  · exact fun j l m => hdiv_fin_of_base τX (vX j) l m (hfin_X_target_base j l m)

end HodgeAtoms
