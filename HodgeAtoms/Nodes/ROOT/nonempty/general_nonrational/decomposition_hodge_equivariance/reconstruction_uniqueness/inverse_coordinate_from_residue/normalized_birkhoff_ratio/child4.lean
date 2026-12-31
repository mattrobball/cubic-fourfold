module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation
public import HodgeAtoms.Nodes.«def».iritani.coordinate_inverse
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_connection_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.normalized_factorization.actual_factor_candidate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.child3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.euler_uniqueness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.ample_energy_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.loop_constant_matrix
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.normalized_comparison_euler
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.normalized_ratio_euler
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.connection_recurrence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite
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

/-- The quotient of the comparison by the normalized blowup descendant has a regular positive factor with the prescribed full exceptional origin. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.child4"]
theorem normalizedBlowupRatioComplement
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
    let DX := effectiveNumericalCurveClasses X.structureMap
    let e := (ampleCurveEnergy X.structureMap ampleX).comp DX.subtype
    let p : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
    let S₀ := 𝒮(p,e,LaurentSeries ℂ)
    let R := 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))
    let ux := hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let uz := hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let origin (a : R) : R := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p _ ((a.coeff 0).coeff 0))
    let scalar (a : LaurentSeries ℂ) : S₀ := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p _ a)
    let coef (a : R) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
    let neg (A : Matrix K K R) := ∀ i j d m k (z : ℤ), 0 < z → coef (A i j) d m k z = 0
    let pos (A : Matrix K K R) := ∀ i j d m k (z : ℤ), z < 0 → coef (A i j) d m k z = 0
    let norm (A : Matrix K K R) := ∀ i j d m k, coef (A i j) d m k 0 =
      coef ((1 : Matrix K K R) i j) d m k 0
    let unit (i : K) : R := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p _ (HahnSeries.C (LaurentPolynomial.C (bXt.repr 1 i))))
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let deg : K → ℤ := Sum.elim (fun i => i.1) (fun i => i.1)
    let stride : ℤ := if Even r then 1 else 2
    let s := stride * ((r : ℤ) - 1)
    let ex := masterFourierNovikovExponents X I r hr codimension g
    -- `z⁻¹` is the variable of the power series: the solution of the blowup has for each power
    -- of `z` a bounded below Laurent support, but no bound uniform in the power.
    let Rpow := 𝒮(p,e,PowerSeries (LaurentSeries ℂ))
    let originPow (a : Rpow) : Rpow := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p _ ((a.coeff 0).coeff 0))
    let coefPow (a : Rpow) d m k (n : ℕ) := (PowerSeries.coeff n ((a.coeff d).coeff m)).coeff k
    let expansion (A : Matrix K K R) (Q : Matrix K K Rpow) := ∀ i j d m k (z : ℤ),
      coef (A i j) d m k z = if z ≤ 0 then coefPow (Q i j) d m k (-z).toNat else 0
    let blowSol := IsDescendantPowerSeriesEvaluation Xt bXt deg p DX e
      (fun d => ((ex.2.1 d).1, s * (ex.2.1 d).2 2)) (fun _ => 1)
    let actual := IritaniReconstructionInputSeries X I r hr codimension g ampleX ampleW h bX bZ hUnitX hUnitZ frame P one hOne hP bXt
    (∀ i, bXt i = finiteSliceKirwanClasses X I r hr codimension g h bX bZ ux uz i) →
    (∃ coords Ψ M, actual coords Ψ M) ∧
    ∀ coords Ψ M, actual coords Ψ M →
    let f (i : K) := coords i - scalar (((coords i).coeff 0).coeff 0)
    let init := Ψ.map origin
    let G := Ring.inverse init * M
    ∃ hInv : ∃! F, IsAdmissibleCoordinateInverse p e f F,
    let F := iritaniCoordinateInverse p e f hInv
    ∃ desc : Matrix K K Rpow, blowSol F desc ∧
    let B := desc.map originPow
    IsUnit B ∧ ∃ U : Matrix K K R, expansion U (Ring.inverse B * desc) ∧
    let Ppos := Ring.inverse U * G
    IsUnit U ∧ IsUnit Ppos ∧ pos Ppos ∧ pos (Ring.inverse Ppos) ∧
      Ppos.map origin = Ring.inverse init ∧ U * Ppos = G := by
  intro K IX IZ DX e p S₀ R ux uz origin scalar coef neg pos norm unit Xt deg stride s ex
    Rpow originPow coefPow expansion blowSol actual hbasis
  have hFac := iritaniActualFactorCandidate X I r hr codimension g ampleX ampleW h
    bX bZ hUnitX hUnitZ frame P one hOne hP bXt hbasis
  refine ⟨hFac.1, ?_⟩
  intro coords Ψ M hactual f init G
  obtain ⟨-, hInv, ΨF, hsubst, -, -, -, -, -, -, hinitU, -, -, -, hΨU, hΨpos,
    hPpos, hΨorigin, hPorigin, _hNU, -, -, -, hNorigin, hG, -⟩ :=
    hFac.2 coords Ψ M hactual
  have hSup := normalizedBlowupRatioSupport X I r hr codimension g ampleX ampleW h
    bX bZ hUnitX hUnitZ frame P one hOne hP bXt hbasis
  obtain ⟨_hInvU, desc, hdesc, hBU, -, U, hexp, hUU, -, -, -, hUorigin⟩ :=
    hSup.2 coords Ψ M hactual
  obtain ⟨ξ, hξ⟩ := ampleCurveEnergy_exists_class X ampleX
  let euler (d : DX) (m : K →₀ ℕ) : ℂ := (e d : ℂ) + ((Finsupp.degree m : ℕ) : ℂ)
  obtain ⟨C, hC⟩ := exists_loopConstant_matrix p e desc
    (fun i j d m => HahnSeries.C (euler d m) * PowerSeries.coeff 1 (((desc i j).coeff d).coeff m))
    (fun i j d m hz => by
      show _ * PowerSeries.coeff 1 (((desc i j).coeff d).coeff m) = 0
      rw [hz, map_zero, mul_zero])
  have hCconst : ∀ (i j : K) (d : DX) (m : K →₀ ℕ) (k z : ℤ), z ≠ 0 → coef (C i j) d m k z = 0 :=
    fun i j d m k z hz => (hC i j d m k z).trans (ite_eq_right hz)
  have hCres : ∀ (i j : K) (d : DX) (m : K →₀ ℕ) (k : ℤ),
      coef (C i j) d m k 0 = euler d m * coefPow (desc i j) d m k 1 := fun i j d m k =>
    (hC i j d m k 0).trans ((ite_eq_left rfl).trans (by rw [HahnSeries.C_mul_eq_smul]; rfl))
  have hC0 : ∀ i j, ((C i j).coeff 0).coeff 0 = 0 := by
    intro i j
    ext k z
    by_cases hz : z = 0
    · subst z
      refine (hCres i j 0 0 k).trans ?_
      have h0 : euler 0 0 = 0 := by simp [euler]
      rw [h0, zero_mul]
      rfl
    · exact (hCconst i j 0 0 k z hz).trans rfl
  let cupMat : Matrix K K ℂ := Matrix.of fun i j =>
    bXt.repr (ordinaryCohomologyPullback ℂ (Point.continuousMap
      (Over.homMk I.blowUpπ rfl : Xt.over ⟶ X.over)) (DirectSum.of _ 2 ξ) * bXt j) i
  have hN := iritaniNormalizedComparison_euler X I r hr codimension g ampleX ampleW h
    bX bZ hUnitX hUnitZ frame P one hOne hP bXt ξ hξ hbasis coords Ψ M hactual hInv ΨF hsubst
    desc hdesc hinitU hΨorigin C ⟨hCconst, hCres⟩
  have hU := iritaniNormalizedRatio_euler X I r hr codimension g ampleX ampleW h
    bX bZ hUnitX hUnitZ frame P one hOne hP bXt ξ hξ hbasis coords Ψ M hactual hInv
    desc hdesc hBU U hexp C ⟨hCconst, hCres⟩
  have he := BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite X.structureMap ampleX
  have hNo : (G * ΨF).map origin =
      (letI : DecidableEq K := LinearOrder.toDecidableEq; (1 : Matrix K K R)) := by
    refine hNorigin.trans ?_
    apply Matrix.ext
    intro i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hUo : U.map origin =
      (letI : DecidableEq K := LinearOrder.toDecidableEq; (1 : Matrix K K R)) := by
    refine hUorigin.trans ?_
    apply Matrix.ext
    intro i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hw : ∀ (d : DX) (m : K →₀ ℕ), (d ≠ 0 ∨ m ≠ 0) → euler d m ≠ 0 := by
    intro d m hdm
    show (e d : ℂ) + ((Finsupp.degree m : ℕ) : ℂ) ≠ 0
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
    by_cases hd : d = 0
    · subst d
      rw [map_zero, zero_add]
      exact_mod_cast mt (Finsupp.degree_eq_zero_iff m).mp (hdm.resolve_left (not_not.mpr rfl))
    · exact (add_pos_of_pos_of_nonneg (he.1 d hd) (Nat.cast_nonneg _)).ne'
  have heq : G * ΨF = U := by
    refine eulerSolution_eq_of_residue p e he.1 he.2 (G * ΨF) U cupMat
      hNo hUo ⟨C, hC0, hCconst, hN⟩ ⟨C, hC0, hCconst, hU⟩ ?_
    intro i j d m k hdm
    have ra := (connectionRecurrence_support p e he.1 he.2 (G * ΨF) C cupMat
      (fun d => (e d : ℂ)) hw hNo hC0 hCconst hN).2.2 i j d m k hdm
    have rb := (connectionRecurrence_support p e he.1 he.2 U C cupMat
      (fun d => (e d : ℂ)) hw hUo hC0 hCconst hU).2.2 i j d m k hdm
    exact mul_left_cancel₀ (hw d m hdm) (ra.trans rb.symm)
  have hGU : G = U * Ring.inverse ΨF :=
    hG.trans (congrArg (fun A : Matrix K K R => A * Ring.inverse ΨF) heq)
  have hP : Ring.inverse U * G = Ring.inverse ΨF :=
    (congrArg (fun A : Matrix K K R => Ring.inverse U * A) hGU).trans
      (Ring.inverse_mul_cancel_left U (Ring.inverse ΨF) hUU)
  refine ⟨hInv, desc, hdesc, hBU, U, hexp, hUU, ?_⟩
  rw [hP, Ring.inverse_inverse hΨU]
  exact ⟨hΨU.ringInverse, hPpos, hΨpos, hPorigin, hGU.symm⟩

end HodgeAtoms
