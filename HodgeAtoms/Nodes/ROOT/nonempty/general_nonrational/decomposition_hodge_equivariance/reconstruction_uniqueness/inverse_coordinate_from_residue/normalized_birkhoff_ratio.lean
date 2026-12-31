module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation
public import HodgeAtoms.Nodes.«def».iritani.coordinate_inverse
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_connection_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.normalized_factorization.actual_factor_candidate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.child3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.child4
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.factor_eq
import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation.unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.constant_vector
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

/-- The negative factor constructed from the Fourier comparison equals the blowup fundamental solution divided by its origin, retaining the full exceptional parameter. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio"]
theorem normalizedBirkhoffRatio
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
    ∃ ΨF : Matrix K K R,
    (∀ i j, IsLoopBulkSubstitution p e F (Ψ i j) (ΨF i j)) ∧
    let N := G * ΨF
    let Ppos := Ring.inverse ΨF
    IsUnit init ∧ IsUnit M ∧ neg M ∧ M.map origin = 1 ∧
    IsUnit ΨF ∧ pos ΨF ∧ pos Ppos ∧ ΨF.map origin = init ∧ Ppos.map origin = Ring.inverse init ∧
    IsUnit N ∧ neg N ∧ neg (Ring.inverse N) ∧ norm N ∧ N.map origin = 1 ∧ G = N * Ppos ∧
    ∃ desc : Matrix K K Rpow, blowSol F desc ∧
    let B := desc.map originPow
    IsUnit B ∧ expansion N (Ring.inverse B * desc) := by
  refine fun hbasis => ?_
  have hFac := iritaniActualFactorCandidate X I r hr codimension g ampleX ampleW h
    bX bZ hUnitX hUnitZ frame P one hOne hP bXt hbasis
  have hSup := normalizedBlowupRatioSupport X I r hr codimension g ampleX ampleW h
    bX bZ hUnitX hUnitZ frame P one hOne hP bXt hbasis
  have hCom := normalizedBlowupRatioComplement X I r hr codimension g ampleX ampleW h
    bX bZ hUnitX hUnitZ frame P one hOne hP bXt hbasis
  refine ⟨hFac.1, ?_⟩
  intro coords Ψ M hactual
  obtain ⟨-, hInv, ΨF, hsubst, -, -, -, -, -, -, hInit, hM, hMneg, hMorigin, hΨU, hΨpos,
    hPpos, hΨorigin, hPorigin, hNU, hNneg, hNinvneg, hNnorm, hNorigin, hG, -⟩ :=
    hFac.2 coords Ψ M hactual
  obtain ⟨hInv₃, desc, hdesc, hBU, -, Uq, hexp, hUU, hUneg, hUinvneg, hUnorm, -⟩ :=
    hSup.2 coords Ψ M hactual
  obtain ⟨hInv₄, desc', hdesc', -, Uq', hexp', -, -, hCpos, -⟩ := hCom.2 coords Ψ M hactual
  have hdd := isDescendantPowerSeriesEvaluation_unique _ _ _ _ _ _ _ _ _ hdesc' hdesc
  subst hdd
  have hUq : Uq' = Uq := loopMatrix_ext _ _ fun i j d m k z =>
    (hexp' i j d m k z).trans (hexp i j d m k z).symm
  subst hUq
  have hN := normalizedFactor_eq_of_complement _ _ _ _ ΨF _ hG hUU hΨU hUneg hUinvneg hNneg hCpos
    hΨpos hUnorm hNnorm
  exact ⟨hInv, ΨF, hsubst, hInit, hM, hMneg, hMorigin, hΨU, hΨpos, hPpos, hΨorigin, hPorigin,
    hNU, hNneg, hNinvneg, hNnorm, hNorigin, hG, desc', hdesc, hBU, fun i j d m k z =>
      (congrArg (fun A : Matrix _ _ _ => ((((A i j).coeff d).coeff m).coeff k).coeff z) hN).trans
        (hexp i j d m k z)⟩

end HodgeAtoms
