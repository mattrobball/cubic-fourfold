module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation
public import HodgeAtoms.Nodes.«def».iritani.coordinate_inverse
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_connection_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.normalized_factorization.actual_factor_candidate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.descendant_ratio_unit_expansion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.coordinate_parity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.birkhoff_equivariance.inverse_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite
import HodgeAtoms.Nodes.«def».iritani.admissible_coordinate_inverse.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.antidiagonal_zero
import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation.unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.origin_ratio
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.origin_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.qde_algebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.origin_cup_commutation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.blowup_bulk_equation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.blowup_divisor_equation
import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes.degree
public noncomputable section
open TauCeti.AlgebraicGeometry.Chow (cyclesOfDimension cycleClass mem_cyclesOfDimension_iff mem_pointsOfDimension)

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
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

/-- The normalized ratio intertwines the pulled-back connection with the reference connection in bulk and logarithmic curve directions. The ordinary geometric descendant trivialization computes the pulled-back covariant derivative on an arbitrary section. The logarithmic identity includes cup by pullbacks from the base. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.child2"]
theorem normalizedBlowupRatioFundamentalSolution
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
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
    let U := Ring.inverse B * desc
    IsUnit desc ∧ IsUnit B ∧ IsUnit U ∧ U.map originPow = 1 ∧
    let Z := PowerSeries (LaurentSeries ℂ)
    let constR (c : Z) : Rpow := TauCeti.NovikovSeries.single 0 (TauCeti.SuperMvPowerSeries.C p _ c)
    -- the variable `z⁻¹`; the connection is written as `∂ + z⁻¹ cup`
    let zinv : Rpow := constR PowerSeries.X
    let bulkD (i : K) (a : Rpow) : Rpow :=
      ⟨fun d => TauCeti.SuperMvPowerSeries.pderiv p (AlgHom.id Z Z) i (a.coeff d),
        fun t => (a.finite_lt t).subset fun d hd =>
          ⟨fun hz => hd.1 (by rw [hz]; exact map_zero _), hd.2⟩⟩
    let logD (χ : N₁[X.over] →+ ℂ) (a : Rpow) : Rpow :=
      ⟨fun d => TauCeti.SuperMvPowerSeries.C p (AlgHom.id Z Z)
        (PowerSeries.C (HahnSeries.C (χ d.val))) * a.coeff d,
        fun t => (a.finite_lt t).subset fun d hd =>
          ⟨fun hz => hd.1 (by rw [hz, mul_zero]), hd.2⟩⟩
    -- The two-point descendant coefficient gives the connection potential.
    -- Its derivative is the quantum term, including the chain rule through F.
    ∃ potential : Matrix K K Rpow,
    (∀ i j d m k n, coefPow (potential i j) d m k n =
      if n = 0 then coefPow (desc i j) d m k 1 else 0) ∧
    let qde (δ : Rpow → Rpow) (cup : Matrix K K Rpow) :=
      let C := cup + potential.map δ
      let solves (A : Matrix K K Rpow) :=
        A.map δ + (cup * A).map (fun a => zinv * a) = (A * C).map (fun a => zinv * a)
      solves desc ∧ solves U
    let intertwines (δ : Rpow → Rpow) (cup : Matrix K K Rpow) :=
      ∀ v : K → Rpow,
        let ref (w : K → Rpow) (i : K) := δ (w i) + zinv * cup.mulVec w i
        let pulled := (Ring.inverse desc).mulVec (ref (desc.mulVec v))
        U.mulVec pulled = ref (U.mulVec v)
    (∀ i, intertwines (bulkD i) 0 ∧ qde (bulkD i) 0) ∧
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
      let φ : Xt.over ⟶ X.over := Over.homMk I.blowUpπ rfl
      ∀ (ξ : Hℂ (TopCat.of (ComplexPoint X.over)) 2),
        let pulled := ordinaryCohomologyPullback ℂ (Point.continuousMap φ) (DirectSum.of _ 2 ξ)
        let cup : Matrix K K Rpow := Matrix.of fun i j =>
          constR (PowerSeries.C (HahnSeries.C (bXt.repr (pulled * bXt j) i)))
        (∀ χ, intertwines (logD χ) cup) ∧
        ∃ χ : N₁[X.over] →+ ℂ,
          (∀ β, χ (mk β) = mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint X.over)) 2 ξ (cl β)) ∧
          qde (logD χ) cup := by
  intro K IX IZ DX e p S₀ R ux uz origin scalar coef neg pos norm unit Xt deg stride s ex
    Rpow originPow coefPow blowSol actual hbasis
  have hFac := iritaniActualFactorCandidate X I r hr codimension g ampleX ampleW h
    bX bZ hUnitX hUnitZ frame P one hOne hP bXt hbasis
  refine ⟨hFac.1, ?_⟩
  intro coords Ψ M hactual f init G
  have hFacActual := hFac.2 coords Ψ M hactual
  rcases hFacActual.2 with ⟨hInv, hFacRest⟩
  refine ⟨hInv, ?_⟩
  intro F
  have hF := iritaniCoordinateInverse_spec p e f hInv
  have hF0 : ∀ i, ((F i).coeff 0).coeff 0 = 0 := fun i =>
    ((isAdmissibleCoordinateInverse_iff p e f F).mp hF i).1
  have hpe := BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite X.structureMap ampleX
  have hf0 : ∀ i, ((f i).coeff 0).coeff 0 = 0 := by
    intro i
    show ((coords i - scalar (((coords i).coeff 0).coeff 0)).coeff 0).coeff 0 = 0
    rw [TauCeti.NovikovSeries.coeff_sub, TauCeti.SuperMvPowerSeries.coeff_sub,
      TauCeti.NovikovSeries.coeff_single_same, TauCeti.SuperMvPowerSeries.coeff_zero_C, sub_self]
  have hFp := inverseAction_H_of_admissible p e hpe.1 hpe.2 f F hF hf0
    (reconstructionCoordinate_parity X I r hr codimension g ampleX ampleW h
      bX bZ hUnitX hUnitZ frame P one hOne hP bXt hbasis coords Ψ M hactual)
  have hdesc := descendantRatioUnitExpansion X I r hr codimension g ampleX ampleW h
    bX bZ hUnitX hUnitZ frame P one hOne hP bXt hbasis F hF0
  obtain ⟨desc, hdescF⟩ := hdesc.1 hFp
  refine ⟨desc, hdescF, ?_⟩
  intro B U
  have hBU3 : IsUnit (desc.map originPow) := (hdesc.2 desc hdescF).1
  have hU1 : (Ring.inverse (desc.map originPow) * desc).map originPow = 1 :=
    originNormalizedMatrix_origin (A := PowerSeries (LaurentSeries ℂ)) p e hpe.1 desc hBU3
  have hQU3 : IsUnit (Ring.inverse (desc.map originPow) * desc) :=
    originUnitMatrix_isUnit p e hpe.1 hpe.2 _ hU1
  have hdescU : IsUnit desc := by
    have hBU : (desc.map originPow) * (Ring.inverse (desc.map originPow) * desc) = desc := by
      rw [← mul_assoc, Ring.mul_inverse_cancel (desc.map originPow) hBU3]
      exact one_mul desc
    rw [← hBU]
    exact hBU3.mul hQU3
  refine ⟨hdescU, hBU3, hQU3, hU1, ?_⟩
  · intro Z constR zinv bulkD logD
    let clampS : TauCeti.SuperMvPowerSeries p (AlgHom.id Z Z) →
        TauCeti.SuperMvPowerSeries p (AlgHom.id Z Z) := fun x =>
      { coeff := fun m => PowerSeries.C (PowerSeries.coeff 1 (x.coeff m))
        coeff_eq_zero_of_not_oddSquarefree := fun {J} hJ => by
          rw [x.coeff_eq_zero_of_not_oddSquarefree hJ, map_zero, map_zero] }
    have hclampS_zero : clampS 0 = 0 := by
      ext m
      simp [clampS]
    let potential : Matrix K K Rpow := Matrix.of fun i j =>
      { coeff := fun d => clampS ((desc i j).coeff d)
        finite_lt := fun Cpt => ((desc i j).finite_lt Cpt).subset (fun d hd => by
          refine ⟨fun h0 => hd.1 ?_, hd.2⟩
          show clampS ((desc i j).coeff d) = 0
          rw [h0, hclampS_zero]) }
    have hpot : ∀ (i j : K) (d : DX) (m : K →₀ ℕ) (k : ℤ) (n : ℕ),
        coefPow (potential i j) d m k n =
          if n = 0 then coefPow (desc i j) d m k 1 else 0 := by
      intro i j d m k n
      have hp : coefPow (potential i j) d m k n =
          (PowerSeries.coeff n (PowerSeries.C (PowerSeries.coeff 1
            (((desc i j).coeff d).coeff m)))).coeff k := rfl
      rw [hp, PowerSeries.coeff_C]
      split_ifs
      · rfl
      · rfl
    refine ⟨potential, hpot, ?_⟩
    · intro qde intertwines
      letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
      letI : IsLocallyNoetherian X.over.left := inferInstanceAs (IsLocallyNoetherian X.scheme)
      letI : IsProjective X.over.hom := X.projective
      letI : LocallyOfFiniteType (X.over.left ↘ Spec (CommRingCat.of ℂ)) :=
        inferInstanceAs (LocallyOfFiniteType X.structureMap)
      letI : SecondCountableTopology (ComplexPoint X.over) :=
        ComplexPoint.secondCountableTopology X.over
      letI : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) X.over.hom :=
        SmoothOfRelativeDimension.of_isIntegral X.over.hom
      have np := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numericalPairing
        X.over (TopologicalSpace.dim X.over.left)
      let divisor (ξ : Hℂ (TopCat.of (ComplexPoint X.over)) 2) :=
        let φ : Xt.over ⟶ X.over := Over.homMk I.blowUpπ rfl
        ordinaryCohomologyPullback ℂ (Point.continuousMap φ) (DirectSum.of _ 2 ξ)
      let cupOf (ξ : Hℂ (TopCat.of (ComplexPoint X.over)) 2) : Matrix K K Rpow :=
        Matrix.of fun i j =>
          constR (PowerSeries.C (HahnSeries.C (bXt.repr (divisor ξ * bXt j) i)))
      let solves (δ : Rpow → Rpow) (cup A : Matrix K K Rpow) :=
        A.map δ + (cup * A).map (fun a => zinv * a) =
          (A * (cup + potential.map δ)).map (fun a => zinv * a)
      have transport := originRatio_intertwines_and_solves p e desc potential
      have hdec : (fun a b : K => LinearOrder.toDecidableEq a b) =
          (inferInstanceAs (DecidableEq (Idx(ιX,ιZ,r)))) := Subsingleton.elim _ _
      rw [hdec] at transport
      suffices hsol : (∀ i, solves (bulkD i) 0 desc) ∧
          (∀ ξ, solves (logD (np.2.choose ξ)) (cupOf ξ) desc) by
        constructor
        · intro i
          obtain ⟨ha, hz, ho, hm, hor⟩ := rpow_bulkD_derivation_axioms p e i
          have htr := transport 0 (bulkD i) _
            ha hz ho hm hor hBU3 hdescU (by rw [zero_mul, mul_zero])
          exact ⟨htr.1, hsol.1 i, htr.2 (hsol.1 i)⟩
        · intro chow rationalize cl mk φ ξ pulled cup
          have hc : cup * desc.map originPow = desc.map originPow * cup :=
            normalizedBlowupOrigin_cup_comm X I r hr codimension g deg p e bXt F hF0 desc hdescF ξ
          have htr (χ : N₁[X.over] →+ ℂ) :
              intertwines (logD χ) cup ∧ (solves (logD χ) cup desc → solves (logD χ) cup U) := by
            obtain ⟨ha, hz, ho, hm, hor⟩ := rpow_logD_derivation_axioms p e (χ.comp DX.subtype)
            exact transport cup (logD χ) id
              ha hz ho hm hor hBU3 hdescU hc
          exact ⟨fun χ => (htr χ).1, np.2.choose ξ, np.2.choose_spec.1 ξ,
            hsol.2 ξ, (htr (np.2.choose ξ)).2 (hsol.2 ξ)⟩
      have hdegp : ∀ i, (deg i : ZMod 2) = p i := by
        rintro (i | i) <;> exact Int.cast_natCast _
      have hbp : ∀ i, ∃ (q : ℕ) (x : _), bXt i = DirectSum.of _ q x ∧ (q : ZMod 2) = p i := by
        intro i
        refine ⟨Sum.elim (fun i => i.1) (fun i => 2 * i.2.1.val + i.1 + 2) i, (bXt i) _, ?_, ?_⟩
        · refine DFinsupp.ext fun q => ?_
          by_cases hq : q = Sum.elim (fun i => i.1) (fun i => 2 * i.2.1.val + i.1 + 2) i
          · subst hq
            rw [DirectSum.of_eq_same]
          · rw [DirectSum.of_eq_of_ne _ _ _ hq, hbasis i]
            exact finiteSliceKirwanClasses_component X I r hr codimension g h bX bZ ux uz i q hq
        · rcases i with i | i
          · rfl
          · show ((2 * i.2.1.val + i.1 + 2 : ℕ) : ZMod 2) = (i.1 : ZMod 2)
            have h2 : (2 : ZMod 2) = 0 := by decide
            push_cast
            rw [h2, zero_mul, zero_add, add_zero]
      constructor
      · intro i
        have hb := blowupDescendant_bulkEquation X I r hr codimension g deg p e bXt F hF0
          hdegp hbp hFp ampleX rfl desc potential hdescF hpot i
        show desc.map (bulkD i) + ((0 : Matrix K K Rpow) * desc).map (fun a => zinv * a) =
          (desc * (0 + potential.map (bulkD i))).map (fun a => zinv * a)
        rw [zero_mul, zero_add, Matrix.map_zero _ (mul_zero _), add_zero]
        exact hb
      · intro ξ
        exact blowupDescendant_divisorEquation X I r hr codimension g deg p e bXt F hF0
          hdegp hbp hFp ampleX rfl desc potential hdescF hpot ξ (np.2.choose ξ)
          (np.2.choose_spec.1 ξ)

end HodgeAtoms
