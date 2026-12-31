module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation
public import HodgeAtoms.Nodes.«def».iritani.coordinate_inverse
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_connection_data
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.divisor_prime
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series.api
import HodgeAtoms.Nodes.«def».iritani.translated_slice_coordinates.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_fs_inputs_exist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.slice_ramification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_curve_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.slice_divisor_vfields
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_reindex.api
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.reindex_translate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.slice_connection_reindex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.slice_divisor_center_columns
import Mathlib.Data.ZMod.Basic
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

/-- In the center-branch rows the divisor connection on the restricted lattice uses the
ordinary center coordinates, the branch character and signed columns. -/
theorem sliceDivisor_center_restricted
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
    let DX := effectiveNumericalCurveClasses X.structureMap
    let e := (ampleCurveEnergy X.structureMap ampleX).comp DX.subtype
    let p : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
    let S₀ := 𝒮(p,e,LaurentSeries ℂ)
    let R := 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))
    let ux := hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let uz := hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let IZ := Σ q, ιZ q
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let cn := masterCenterNormalData X I r hr codimension
    let deg : K → ℤ := Sum.elim (fun i => i.1) (fun i => i.1)
    let stride : ℕ := if Even r then 1 else 2
    let ex := masterFourierNovikovExponents X I r hr codimension g
    let L := N₁[X.over] × ℤ
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let HY := OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ
    let HZ := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
    let φZ (i : IZ) : HZ := ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
      (DirectSum.of _ i.1 (bZ i.1 i.2))
    let actual := IritaniReconstructionInputSeries X I r hr codimension g ampleX ampleW h bX bZ hUnitX hUnitZ frame P one hOne hP bXt
    (∀ i, bXt i = finiteSliceKirwanClasses X I r hr codimension g h bX bZ ux uz i) →
    ∀ (coords : K → S₀) (Ψ M : Matrix K K R), actual coords Ψ M →
    let point (i : K) (l : L) (m : K →₀ ℕ) : ℂ :=
      if hd : l.1 ∈ DX then
        (((coords i).coeff ⟨l.1,hd⟩).coeff m).coeff l.2 else 0
    let τY (l : L) (m : K →₀ ℕ) : HY :=
      if l = 0 then ∑ a, if m = Finsupp.single a 1 then bXt a else 0 else 0
    let τZ (t : Fin (r - 1)) (l : L) (m : K →₀ ℕ) : HZ :=
      ∑ i : IZ, point (.inr ⟨i.1, t, i.2⟩) l m • φZ i +
        (if l = (0, -(stride : ℤ)) ∧ m = 0 then (((r - 1 : ℕ) : ℂ) * lambdaPhase r t.val) • 1 else 0) -
        (if l = 0 ∧ m = 0 then ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
          (masterCenterBranchShift X I r hr codimension t) else 0)
    let entry (t : Fin (r - 1)) (i : IZ) (j : K) (l : L) (m : K →₀ ℕ) (n : ℕ) : ℂ :=
      if hd : l.1 ∈ DX then
        (-1 : ℂ) ^ (TauCeti.oddDegree p m * i.1) *
          (((((Ψ (.inr ⟨i.1, t, i.2⟩) j).coeff ⟨l.1,hd⟩).coeff m).coeff l.2).coeff n) else 0
    let sign (u m : K →₀ ℕ) : ℤ := if u ≤ m ∧ ∀ i, Odd (deg i) → m i ≤ 1 then
      bulkKoszulSign deg (u.toMultiset.sort ++ (m - u).toMultiset.sort).get else 0
    let unitColumn (j : K) (l : L) (m : K →₀ ℕ) : Polynomial HY :=
      if l = 0 ∧ m = 0 then Polynomial.C (bXt j) else 0
    let exY (d : effectiveNumericalCurveClasses Xt.structureMap) : L :=
      ((ex.2.1 d).1, (stride : ℤ) * ((r : ℤ) - 1) * (ex.2.1 d).2 2)
    let exZ (d : effectiveNumericalCurveClasses cn.1.structureMap) : L :=
      ((ex.2.2 d).1.1, (stride : ℤ) * (ex.2.2 d).2)
    let chZ (t : Fin (r - 1)) (d : effectiveNumericalCurveClasses cn.1.structureMap) : ℂ :=
      Complex.exp (hScalar r t.val * ((ex.2.2 d).2 : ℂ))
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
    ∀ (ξ : Hℂ (TopCat.of (ComplexPoint X.over)) 2) (χ : N₁[X.over] →+ ℂ),
    (∀ β, χ (mk β) = mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint X.over)) 2 ξ (cl β)) →
    ∀ wt : L →+ ℂ, (∀ l, wt (l, 0) = χ l) → (∀ k, wt (0, k) = 0) →
    let ξX : HX := DirectSum.of _ 2 ξ
    let ξY : HY := ordinaryCohomologyPullback ℂ (Point.continuousMap
      (Over.homMk I.blowUpπ rfl : Xt.over ⟶ X.over)) ξX
    let ξZ : HZ := ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
      (ordinaryCohomologyPullback ℂ (Point.continuousMap
        (Over.homMk I.subschemeι rfl : Z[X.over,I] ⟶ X.over)) ξX)
    ∃ (v : Fin (r - 1) → K → L → (K →₀ ℕ) → Polynomial HZ)
      (nY nZ : ℕ) (cY : Module.Basis (Fin nY) ℂ HY) (cZ : Module.Basis (Fin nZ) ℂ HZ)
      (dY : Fin nY → ℕ) (dZ : Fin nZ → ℕ)
      (BY : HY ≃ₗ[ℂ] Module.Dual ℂ HY) (BZ : HZ ≃ₗ[ℂ] Module.Dual ℂ HZ)
      (corY : effectiveNumericalCurveClasses Xt.structureMap → ℕ → List HY → Module.Dual ℂ HY)
      (corZ : effectiveNumericalCurveClasses cn.1.structureMap → ℕ → List HZ → Module.Dual ℂ HZ),
      (∀ t j l m n, (v t j l m).coeff n = ∑ i : IZ, entry t i j l m n • φZ i) ∧
      (∀ i, ∃ x, cY i = DirectSum.of _ (dY i) x) ∧ (∀ i, ∃ x, cZ i = DirectSum.of _ (dZ i) x) ∧
      OrdinaryFundamentalSolutionInputs Xt BY corY ∧ OrdinaryFundamentalSolutionInputs cn.1 BZ corZ ∧
      ∀ t j l m,
        let src := divisorVPrime Xt deg exY (fun _ => 1) cY dY BY corY wt ξY τY (unitColumn j)
        divisorVPrime cn.1 deg exZ (chZ t) cZ dZ BZ corZ wt ξZ (τZ t) (v t j) l m =
          ∑ᶠ s : L × (K →₀ ℕ), sign s.2 m •
            ∑ i, bXt.repr ((src s.1 s.2).coeff 0) i • v t i (l - s.1) (m - s.2) := by
  intro K DX e p S₀ R ux uz IZ Xt cn deg stride ex L HX HY HZ φZ actual hbasis coords Ψ M hactual point τY τZ
    entry sign unitColumn exY exZ chZ chow rationalize cl mk ξ χ hχ wt hwt1 hwt2 ξX ξY ξZ
  let E := (N₁[X.over] × (Fin 3 → ℤ)) × ℤ
  let φ : L →+ E :=
    { toFun := fun l => ((l.1, 0), l.2)
      map_zero' := rfl
      map_add' := fun _ _ => Prod.ext (Prod.ext rfl (zero_add _).symm) rfl }
  have hi : Function.Injective φ := fun x y he =>
    Prod.ext (congrArg (fun q : E => q.1.1) he) (congrArg (fun q : E => q.2) he)
  have he0 (l : L) : φ l = 0 ↔ l = 0 := map_eq_zero_iff φ hi
  have hshift (l : L) : φ l = (0, -(stride : ℤ)) ↔ l = (0, -(stride : ℤ)) := by
    constructor
    · intro h
      exact Prod.ext (congrArg (fun q : E => q.1.1) h) (congrArg (fun q : E => q.2) h)
    · intro h
      rw [h]
      rfl
  have extend {A : Type} [AddCommMonoid A] (u : L → (K →₀ ℕ) → A)
      (U : E → (K →₀ ℕ) → A) (h1 : ∀ l m, U (φ l) m = u l m)
      (h0 : ∀ l m, l.1.2 ≠ 0 → U l m = 0) : FourierCoefficientReindex φ u U := by
    obtain ⟨W, hw⟩ := fourierCoefficientReindex_exists_of_injective hi u
    have h : U = W := by
      funext l m
      by_cases hz : l.1.2 = 0
      · have hl : l = φ (l.1.1,l.2) := Prod.ext (Prod.ext rfl hz) rfl
        rw [hl, h1, fourierCoefficientReindex_apply_of_injective hw hi]
      rw [h0 l m hz]
      exact (fourierCoefficientReindex_eq_zero hw l m fun d hd =>
        (hz (congrArg (fun q : E => q.1.2) hd.symm)).elim).symm
    exact h.symm ▸ hw
  let retract : E →+ L :=
    { toFun := fun q => (q.1.1, q.2)
      map_zero' := rfl
      map_add' := fun _ _ => Prod.ext rfl rfl }
  let wtE : E →+ ℂ := wt.comp retract
  have hwt1E : ∀ l, wtE ((l, 0), 0) = χ l := fun l => by
    simpa [wtE, retract] using hwt1 l
  have hwt2E : ∀ k, wtE (0, k) = 0 := fun k => by
    simpa [wtE, retract] using hwt2 k
  have hwt3E : ∀ k, wtE ((0, Pi.single 2 k), 0) = 0 := fun k => by
    simpa [wtE, retract] using hwt2 (0 : ℤ)
  have hη : ∀ l : L, wtE (φ l) = wt l := fun l => rfl
  obtain ⟨W, nY, nZ, cY, cZ, dY, dZ, BY, BZ, corY, corZ, hw, hcY, hcZ, hY, hZ, hconn⟩ :=
    sliceDivisor_center_columns X I r hr codimension g ampleX ampleW h bX bZ hUnitX hUnitZ
      frame P one hOne hP bXt hbasis coords Ψ M hactual ξ χ hχ wtE hwt1E hwt2E hwt3E
  let v (t : Fin (r - 1)) (j : K) (l : L) := W t j (φ l)
  have hv (t : Fin (r - 1)) (j : K) : FourierCoefficientReindex φ (v t j) (W t j) := by
    refine extend _ _ (fun _ _ => rfl) ?_
    intro l m hz
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro n
    rw [hw t j l m n, Polynomial.coeff_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    dsimp only
    split <;> simp
  let TY (l : E) (m : K →₀ ℕ) : HY :=
    if l = 0 then ∑ a, if m = Finsupp.single a 1 then bXt a else 0 else 0
  let TYj (j : K) (l : E) (m : K →₀ ℕ) : Polynomial HY :=
    if l = 0 ∧ m = 0 then Polynomial.C (bXt j) else 0
  have hne (l : E) (hz : l.1.2 ≠ 0) : l ≠ 0 :=
    fun he => hz (congrArg (fun q : E => q.1.2) he)
  have hTY : FourierCoefficientReindex φ τY TY :=
    extend _ _ (by intro l m; simp only [TY, τY, he0])
      (by intro l m hz; simp [TY, hne l hz])
  have hTYj (j : K) : FourierCoefficientReindex φ (unitColumn j) (TYj j) :=
    extend _ _ (by intro l m; simp only [TYj, unitColumn, he0])
      (by intro l m hz; simp [TYj, hne l hz])
  let TZ (t : Fin (r - 1)) (l : E) (m : K →₀ ℕ) : HZ :=
    (∑ i : IZ,
      (if hd : l.1.1 ∈ DX then
        if l.1.2 = 0 then (((coords (.inr ⟨i.1, t, i.2⟩)).coeff ⟨l.1.1, hd⟩).coeff m).coeff l.2
        else 0 else 0) • φZ i) +
      (if l = (0, -(stride : ℤ)) ∧ m = 0 then
        (((r - 1 : ℕ) : ℂ) * lambdaPhase r t.val) • 1 else 0) -
      (if l = 0 ∧ m = 0 then ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
        (masterCenterBranchShift X I r hr codimension t) else 0)
  have hTZ (t : Fin (r - 1)) : FourierCoefficientReindex φ (τZ t) (TZ t) := by
    refine extend _ _ ?_ ?_
    · intro l m
      simp only [TZ, τZ, point]
      simp only [he0 l, hshift l]
      by_cases hd : l.1 ∈ DX <;> simp [φ, hd]
    · intro l m hz
      have hneS : l ≠ (0, -(stride : ℤ)) := fun he =>
        hz (congrArg (fun q : E => q.1.2) he)
      simp [TZ, hz, hne l hz, hneS]
  have hp : ∀ a : K, Odd (deg a) ↔ p a = 1 := by
    intro a
    rcases a with i | ⟨q, t, i⟩
    · change Odd ((i.1 : ℕ) : ℤ) ↔ ((i.1 : ℕ) : ZMod 2) = 1
      rw [Int.odd_natCast, ZMod.natCast_eq_one_iff_odd]
    · change Odd ((q : ℕ) : ℤ) ↔ ((q : ℕ) : ZMod 2) = 1
      rw [Int.odd_natCast, ZMod.natCast_eq_one_iff_odd]
  have hodd_unit : ∀ (j : K) (l : L) (m : K →₀ ℕ),
      (∃ a, Odd (deg a) ∧ 1 < m a) → unitColumn j l m = 0 := by
    intro j l m hm
    obtain ⟨a, ha, hgt⟩ := hm
    have hm0 : m ≠ 0 := by
      intro h0
      simp [h0] at hgt
    simp [unitColumn, hm0]
  have hodd_v : ∀ (t : Fin (r - 1)) (j : K) (l : L) (m : K →₀ ℕ),
      (∃ a, Odd (deg a) ∧ 1 < m a) → v t j l m = 0 := by
    intro t j l m hm
    have hns : ¬ TauCeti.OddSquarefree p m := by
      intro hsq
      obtain ⟨a, ha, hgt⟩ := hm
      have hpa : p a = 1 := (hp a).mp ha
      exact not_lt.mpr ((TauCeti.oddSquarefree_iff.mp hsq) a hpa) hgt
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro n
    rw [show v t j l m = W t j (φ l) m from rfl, hw t j (φ l) m n, Polynomial.coeff_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hd : l.1 ∈ DX
    · have hcoeff : ((Ψ (.inr ⟨i.1, t, i.2⟩) j).coeff (⟨l.1, hd⟩ : DX)).coeff m = 0 :=
        TauCeti.SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hns
      simp [φ, hcoeff]
    · dsimp only
      rw [dite_eq_right (show ¬ ((φ l).1.1 ∈ DX) from hd)]
      simp
  refine ⟨v, nY, nZ, cY, cZ, dY, dZ, BY, BZ, corY, corZ, ?_, hcY, hcZ, hY, hZ, ?_⟩
  · intro t j l m n
    rw [show v t j l m = W t j (φ l) m from rfl, hw t j (φ l) m n]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
  · intro t j
    let src := divisorVPrime Xt deg exY (fun _ => 1) cY dY BY corY wt ξY τY (unitColumn j)
    let out := divisorVPrime cn.1 deg exZ (chZ t) cZ dZ BZ corZ wt ξZ (τZ t) (v t j)
    obtain ⟨srcW, hs⟩ := fourierCoefficientReindex_exists_of_injective hi src
    obtain ⟨outW, ho⟩ := fourierCoefficientReindex_exists_of_injective hi out
    refine slice_connection_reindex φ hi (v t) (W t) (hv t)
      (fun (y : Polynomial HY) i => bXt.repr (y.coeff 0) i) sign src srcW
      (fourierCoefficientReindex_apply_of_injective hs hi) out outW
      (fourierCoefficientReindex_apply_of_injective ho hi) ?_
    rw [eq_divisorVPrime_of_reindex Xt deg exY (fun _ => 1) cY dY BY corY hY
          τY (unitColumn j) src (hodd_unit j) wt ξY φ hi wtE hη TY (TYj j) srcW hTY rfl
          (hTYj j) hs,
        eq_divisorVPrime_of_reindex cn.1 deg exZ (chZ t) cZ dZ BZ corZ hZ
          (τZ t) (v t j) out (hodd_v t j) wt ξZ φ hi wtE hη (TZ t) (W t j) outW (hTZ t) rfl
          (hv t j) ho]
    exact hconn t j
end HodgeAtoms
