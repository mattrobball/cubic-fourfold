module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation
public import HodgeAtoms.Nodes.«def».iritani.coordinate_inverse
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_connection_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.actual_factors
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.actual_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.actual_comparison_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.actual_descendant_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.factor_weights
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.connection_recurrence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_nonpos_inverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.descendant_ratio_unit_expansion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.ample_energy_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.loop_constant_matrix
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.normalized_comparison_euler
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.coordinate_parity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.birkhoff_equivariance.inverse_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite
import HodgeAtoms.Nodes.«def».iritani.admissible_coordinate_inverse.api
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

/-- The inverse of the translated combined coordinates evaluates the geometric regular comparison. Multiplying by that comparison gives the normalized negative factor. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.normalized_factorization.actual_factor_candidate"]
theorem iritaniActualFactorCandidate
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
    let blowSol := IsDescendantPowerSeriesEvaluation Xt bXt deg p DX e
      (fun d => ((ex.2.1 d).1, s * (ex.2.1 d).2 2)) (fun _ => 1)
    let lattice := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let degV : K → ℤ := Sum.elim (fun i => i.1)
      (fun i => (i.1 : ℤ) + 2 * (i.2.1.val : ℤ) + 2)
    let degE : K → ℤ := Sum.elim (fun i => i.1) (fun i => (i.1 : ℤ) + r)
    let wt (d : DX) (m : K →₀ ℕ) (k z : ℤ) :=
      lattice.1.2.2.2 (d.val, 0) + m.sum (fun i a => (a : ℤ) * (2 - deg i)) +
        (if Even r then -2 else -1) * k + 2 * z
    let homogeneous (src tgt : K → ℤ) (A : Matrix K K R) :=
      ∀ i j d m k z, coef (A i j) d m k z ≠ 0 → wt d m k z = src j - tgt i
    let actual := IritaniReconstructionInputSeries X I r hr codimension g ampleX ampleW h bX bZ hUnitX hUnitZ frame P one hOne hP bXt
    (∀ i, bXt i = finiteSliceKirwanClasses X I r hr codimension g h bX bZ ux uz i) →
    (∃ coords Ψ M, actual coords Ψ M) ∧
    ∀ coords Ψ M, actual coords Ψ M →
    let f (i : K) := coords i - scalar (((coords i).coeff 0).coeff 0)
    let init := Ψ.map origin
    let G := Ring.inverse init * M
    IsUnit (Matrix.of fun i j : K => ((f i).coeff 0).coeff (Finsupp.single j 1)) ∧
    ∃ hInv : ∃! F, IsAdmissibleCoordinateInverse p e f F,
    let F := iritaniCoordinateInverse p e f hInv
    ∃ ΨF : Matrix K K R,
    (∀ i j, IsLoopBulkSubstitution p e F (Ψ i j) (ΨF i j)) ∧
    let N := G * ΨF
    let Ppos := Ring.inverse ΨF
    homogeneous degE degE M ∧ homogeneous degV degV N ∧
    homogeneous degV degV (Ring.inverse N) ∧ homogeneous degE degV Ppos ∧
    homogeneous degV degE ΨF ∧
    (∀ i d m k, (((F i).coeff d).coeff m).coeff k ≠ 0 → wt d m k 0 = 2 - degV i) ∧
    IsUnit init ∧ IsUnit M ∧ neg M ∧ M.map origin = 1 ∧
    IsUnit ΨF ∧ pos ΨF ∧ pos Ppos ∧ ΨF.map origin = init ∧ Ppos.map origin = Ring.inverse init ∧
    IsUnit N ∧ neg N ∧ neg (Ring.inverse N) ∧ norm N ∧ N.map origin = 1 ∧ G = N * Ppos ∧
    (∀ i j, IsLoopBulkSubstitution p e F ((Ring.inverse Ψ) i j) (Ppos i j)) := by
  intro K IX IZ DX e p S₀ R ux uz origin scalar coef neg pos norm unit Xt deg stride s ex blowSol lattice degV degE wt homogeneous actual hbasis
  refine ⟨iritaniReconstructionInputSeries_exists X I r hr codimension g ampleX ampleW h
    bX bZ hUnitX hUnitZ frame P one hOne hP bXt hbasis, ?_⟩
  intro coords Ψ M hactual f init G
  obtain ⟨hJ, hInv, ΨF, hsub, hFw, hinit, hM, hnM, hM0, hΨF, hpΨF, hpP, hΨF0, hP0, hNu, hN0, hGN,
    hinvsub⟩ := iritaniActualRegularFactors X I r hr codimension g ampleX ampleW h
      bX bZ hUnitX hUnitZ frame P one hOne hP bXt hbasis coords Ψ M hactual
  have he := BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite X.structureMap ampleX
  have hF := iritaniCoordinateInverse_spec p e f hInv
  have hF0 : ∀ i, ((iritaniCoordinateInverse p e f hInv i).coeff 0).coeff 0 = 0 := fun i =>
    ((isAdmissibleCoordinateInverse_iff p e f _).mp hF i).1
  have hf0 : ∀ i, ((f i).coeff 0).coeff 0 = 0 := by
    intro i
    show ((coords i - scalar (((coords i).coeff 0).coeff 0)).coeff 0).coeff 0 = 0
    rw [TauCeti.NovikovSeries.coeff_sub, TauCeti.SuperMvPowerSeries.coeff_sub,
      TauCeti.NovikovSeries.coeff_single_same, TauCeti.SuperMvPowerSeries.coeff_zero_C, sub_self]
  have hFp := inverseAction_H_of_admissible p e he.1 he.2 f _ hF hf0
    (reconstructionCoordinate_parity X I r hr codimension g ampleX ampleW h
      bX bZ hUnitX hUnitZ frame P one hOne hP bXt hbasis coords Ψ M hactual)
  obtain ⟨desc, hdesc⟩ := (descendantRatioUnitExpansion X I r hr codimension g ampleX ampleW h
    bX bZ hUnitX hUnitZ frame P one hOne hP bXt hbasis _ hF0).1 hFp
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
      coef (C i j) d m k 0 = euler d m * (PowerSeries.coeff 1 (((desc i j).coeff d).coeff m)).coeff k := fun i j d m k =>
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
  have hE := iritaniNormalizedComparison_euler X I r hr codimension g ampleX ampleW h
    bX bZ hUnitX hUnitZ frame P one hOne hP bXt ξ hξ hbasis coords Ψ M hactual hInv ΨF hsub
    desc hdesc hinit hΨF0 C ⟨hCconst, hCres⟩
  have hw : ∀ (d : DX) (m : K →₀ ℕ), (d ≠ 0 ∨ m ≠ 0) → euler d m ≠ 0 := by
    intro d m hdm
    show (e d : ℂ) + ((Finsupp.degree m : ℕ) : ℂ) ≠ 0
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
    by_cases hd : d = 0
    · subst d
      rw [map_zero, zero_add]
      exact_mod_cast mt (Finsupp.degree_eq_zero_iff m).mp (hdm.resolve_left (not_not.mpr rfl))
    · exact (add_pos_of_pos_of_nonneg (he.1 d hd) (Nat.cast_nonneg _)).ne'
  have hdec : (fun a b : K => LinearOrder.toDecidableEq a b) =
      (inferInstanceAs (DecidableEq (Idx(ιX,ιZ,r)))) := Subsingleton.elim _ _
  have hrec := connectionRecurrence_support p e he.1 he.2 (G * ΨF) C cupMat
    (fun d => (e d : ℂ)) hw
  rw [hdec] at hrec
  obtain ⟨hnN, hnorm, -⟩ := hrec hN0 hC0 hCconst hE
  have hinvN := loopNonpos_inverse_of_origin_one p e he.1 he.2 (G * ΨF)
  rw [hdec] at hinvN
  have hwts := loopFactor_weights p e he.1 he.2
    (lattice.1.2.2.2.comp ((AddMonoidHom.inl _ _).comp DX.subtype))
    (if Even r then -2 else -1) degV degE deg _ hF0 Ψ M ΨF hsub
  rw [hdec] at hwts
  have hMw := iritaniActualDescendant_weight X I r hr codimension g ampleX ampleW h
    bX bZ hUnitX hUnitZ frame P one hOne hP bXt hbasis coords Ψ M hactual
  obtain ⟨w1, w2, w3, w4⟩ := hwts hFw
    (iritaniActualComparison_weight X I r hr codimension g ampleX ampleW h
      bX bZ hUnitX hUnitZ frame P one hOne hP bXt hbasis coords Ψ M hactual) hMw hinit hΨF hNu
  exact ⟨hJ, hInv, ΨF, hsub, hMw, w1, w2, w3, w4, hFw, hinit, hM, hnM, hM0, hΨF, hpΨF, hpP, hΨF0,
    hP0, hNu, hnN, hinvN hNu hN0 hnN, hnorm, hN0, hGN, hinvsub⟩

end HodgeAtoms
