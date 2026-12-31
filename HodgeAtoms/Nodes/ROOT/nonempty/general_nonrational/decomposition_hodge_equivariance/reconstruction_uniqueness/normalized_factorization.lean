module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation
public import HodgeAtoms.Nodes.«def».iritani.coordinate_inverse
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_connection_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.normalized_factorization.actual_factor_candidate
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.normalized_factorization.support_uniqueness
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

/-- The shifted descendant blocks have a unique normalized factorization whose inverse positive factor is the descended Fourier comparison evaluated at the combined inverse coordinate. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.normalized_factorization"]
theorem iritaniNormalizedFactorization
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
    (∀ (A B : Matrix K K R), IsUnit A → IsUnit B → neg A → neg (Ring.inverse A) →
      norm A → A.map origin = 1 → pos B → pos (Ring.inverse B) →
      B.map origin = Ring.inverse init → G = A * B → A = N ∧ B = Ppos) := by
  -- Candidate before the Kirwan binder: bare `intro` peels `let` Types (e.g. `K`).
  have hCand :=
    iritaniActualFactorCandidate X I r hr codimension g ampleX ampleW h bX bZ hUnitX hUnitZ
      frame P one hOne hP bXt
  refine fun hKirwan => ?_
  have hAll := hCand hKirwan
  refine ⟨hAll.1, fun coords Ψ M hActual => ?_⟩
  have hProp := hAll.2 coords Ψ M hActual
  obtain ⟨hJac, hInvEx, hRest⟩ := hProp
  obtain ⟨ΨF, hSubst, hRest⟩ := hRest
  obtain ⟨hHomM, hHomN, hHomNinv, hHomPpos, hHomΨF, hHomF, hUnitInit, hUnitM, hNegM,
    hMorigin, hUnitΨF, hPosΨF, hPosPpos, hΨForigin, hPposOrigin, hUnitN, hNegN, hNegNinv,
    hNormN, hNorigin, hFactor, _hInvSubst⟩ := hRest
  refine ⟨hJac, ⟨hInvEx, ΨF, hSubst, hHomM, hHomN, hHomNinv, hHomPpos, hHomΨF, hHomF,
    hUnitInit, hUnitM, hNegM, hMorigin, hUnitΨF, hPosΨF, hPosPpos, hΨForigin, hPposOrigin,
    hUnitN, hNegN, hNegNinv, hNormN, hNorigin, hFactor, ?_⟩⟩
  intro A B hUnitA hUnitB hNegA hNegAinv hNormA hAorigin hPosB hPosBinv hBorigin hG
  -- pos (Ring.inverse Ppos): Ring.inverse (Ring.inverse ΨF) = ΨF and pos ΨF.
  have hPosPinv : ∀ i j d m k (z : ℤ), z < 0 →
      ((((((Ring.inverse (Ring.inverse ΨF)) i j).coeff d).coeff m).coeff k).coeff z) = 0 := by
    intro i j d m k z hz
    simpa [Ring.inverse_inverse hUnitΨF] using hPosΨF i j d m k z hz
  have hId := iritaniNormalizedFactorization_comparison
    (p := _) (e := _) (G := _) (N := _) (Ppos := _)
    (A := A) (B := B) (hGN := hFactor) (hGAB := hG)
    (hUnitA := hUnitA) (hUnitP := hUnitΨF.ringInverse)
    (hNegA := hNegA) (hNegAinv := hNegAinv) (hNegN := hNegN)
    (hPosB := hPosB) (hPosPinv := hPosPinv) (hNormA := hNormA) (hNormN := hNormN)
  have hAinv : Ring.inverse A * A = 1 := Ring.inverse_mul_cancel A hUnitA
  have hAmul : A * Ring.inverse A = 1 := Ring.mul_inverse_cancel A hUnitA
  have hAeq := calc
    A = A * 1 := (mul_one A).symm
    _ = A * (Ring.inverse A * _) := by rw [hId]
    _ = _ := by rw [← mul_assoc, hAmul, one_mul]
  have hAB : A * B = A * Ring.inverse ΨF := by
    rw [← hG, hFactor, hAeq]
  refine ⟨hAeq, ?_⟩
  show B = Ring.inverse ΨF
  calc
    B = Ring.inverse A * (A * B) := by rw [← mul_assoc, hAinv, one_mul]
    _ = Ring.inverse A * (A * Ring.inverse ΨF) := by rw [hAB]
    _ = Ring.inverse ΨF := by rw [← mul_assoc, hAinv, one_mul]

end HodgeAtoms
