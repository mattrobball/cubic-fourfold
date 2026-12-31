module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation
public import HodgeAtoms.Nodes.«def».iritani.coordinate_inverse
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_connection_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.coordinate_parity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.birkhoff_equivariance.inverse_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite
import HodgeAtoms.Nodes.«def».iritani.admissible_coordinate_inverse.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.origin_ratio
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.origin_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.qde_algebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.origin_cup_commutation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.blowup_bulk_equation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.blowup_divisor_equation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.euler_derivation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.bulk_euler_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.loop_expansion_product
import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes.degree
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
local notation "ℙ" => PowerSeries (LaurentSeries ℂ)

/-- The normalized descendant matrix of the blowup satisfies the Euler equation of the quantum
connection of the blowup, with the quantum terms of the descendant matrix itself. -/
theorem iritaniNormalizedRatio_euler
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
    let origin (a : R) : R := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p _ ((a.coeff 0).coeff 0))
    let scalar (a : LaurentSeries ℂ) : S₀ := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p _ a)
    let coef (a : R) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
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
    ∀ ξ : Hℂ (TopCat.of (ComplexPoint X.over)) 2,
    (∀ β, ((ampleCurveEnergy X.structureMap ampleX (mk β) : ℝ) : ℂ) =
      mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint X.over)) 2 ξ (cl β)) →
    let euler (d : DX) (m : K →₀ ℕ) : ℂ := (e d : ℂ) + ((Finsupp.degree m : ℕ) : ℂ)
    let loopConst (C : Matrix K K R) := ∀ (i j : K) (d : DX) (m : K →₀ ℕ) (k z : ℤ),
      z ≠ 0 → coef (C i j) d m k z = 0
    let constMatrix (H : Matrix K K ℂ) : Matrix K K R := Matrix.of fun i j =>
      TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p _ (HahnSeries.C (LaurentPolynomial.C (H i j))))
    let cupBlowup : Matrix K K ℂ := Matrix.of fun i j =>
      bXt.repr (ordinaryCohomologyPullback ℂ (Point.continuousMap
        (Over.homMk I.blowUpπ rfl : Xt.over ⟶ X.over)) (DirectSum.of _ 2 ξ) * bXt j) i
    let actual := IritaniReconstructionInputSeries X I r hr codimension g ampleX ampleW h bX bZ hUnitX hUnitZ frame P one hOne hP bXt
    (∀ i, bXt i = finiteSliceKirwanClasses X I r hr codimension g h bX bZ ux uz i) →
    ∀ (coords : K → S₀) (Ψ M : Matrix K K R), actual coords Ψ M →
    let f (i : K) : S₀ := coords i - scalar (((coords i).coeff 0).coeff 0)
    ∀ (hInv : ∃! F : K → S₀, IsAdmissibleCoordinateInverse p e f F),
    let F : K → S₀ := iritaniCoordinateInverse p e f hInv
    ∀ desc : Matrix K K Rpow, blowSol F desc →
    let resBlowup (C : Matrix K K R) := loopConst C ∧
      ∀ i j d m k, coef (C i j) d m k 0 = euler d m * coefPow (desc i j) d m k 1
    let expansion (A : Matrix K K R) (Q : Matrix K K Rpow) :=
      ∀ (i j : K) (d : DX) (m : K →₀ ℕ) (k z : ℤ),
        coef (A i j) d m k z = if z ≤ 0 then coefPow (Q i j) d m k (-z).toNat else 0
    let B : Matrix K K Rpow := desc.map originPow
    IsUnit B → ∀ U : Matrix K K R, expansion U (Ring.inverse B * desc) →
    ∀ C, resBlowup C → ∀ (i j : K) (d : DX) (m : K →₀ ℕ) (k z : ℤ),
      euler d m * coef (U i j) d m k z =
        coef ((U * (constMatrix cupBlowup + C) - constMatrix cupBlowup * U) i j) d m k (z + 1) := by
  intro K DX e p S₀ R ux uz origin scalar coef Xt deg stride s ex Rpow originPow coefPow blowSol chow
    rationalize cl mk ξ hξ euler loopConst constMatrix cupBlowup actual hbasis coords Ψ M hactual f hInv F desc hdesc
    resBlowup expansion B hBU U hU C hCres i j d m k z
  -- 1. The energy is positive and finite, and the degree/parity data match.
  have hpe := BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite X.structureMap ampleX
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
  have hF := iritaniCoordinateInverse_spec p e f hInv
  have hF0 : ∀ i, ((F i).coeff 0).coeff 0 = 0 := fun i =>
    ((isAdmissibleCoordinateInverse_iff p e f F).mp hF i).1
  have hf0 : ∀ i, ((f i).coeff 0).coeff 0 = 0 := by
    intro i
    show ((coords i - scalar (((coords i).coeff 0).coeff 0)).coeff 0).coeff 0 = 0
    rw [TauCeti.NovikovSeries.coeff_sub, TauCeti.SuperMvPowerSeries.coeff_sub,
      TauCeti.NovikovSeries.coeff_single_same, TauCeti.SuperMvPowerSeries.coeff_zero_C, sub_self]
  have hFp := inverseAction_H_of_admissible p e hpe.1 hpe.2 f F hF hf0
    (reconstructionCoordinate_parity X I r hr codimension g ampleX ampleW h
      bX bZ hUnitX hUnitZ frame P one hOne hP bXt hbasis coords Ψ M hactual)
  -- 2. The quantum potential: only the first power-series coefficient, as a constant.
  let clampS : TauCeti.SuperMvPowerSeries p (AlgHom.id (PowerSeries (LaurentSeries ℂ))
      (PowerSeries (LaurentSeries ℂ))) →
      TauCeti.SuperMvPowerSeries p (AlgHom.id (PowerSeries (LaurentSeries ℂ))
        (PowerSeries (LaurentSeries ℂ))) := fun x =>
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
    split_ifs <;> rfl
  -- 3. `desc` is a unit: its origin specialization is (by B and the ratio) ...
  have hBU3 : IsUnit B := hBU
  have hU1 : (Ring.inverse B * desc).map originPow = 1 :=
    originNormalizedMatrix_origin (A := PowerSeries (LaurentSeries ℂ)) p e hpe.1 desc hBU3
  have hQU3 : IsUnit (Ring.inverse B * desc) :=
    originUnitMatrix_isUnit p e hpe.1 hpe.2 _ hU1
  have hdescU : IsUnit desc := by
    have hBU' : B * (Ring.inverse B * desc) = desc := by
      rw [← mul_assoc, Ring.mul_inverse_cancel B hBU3]
      exact one_mul desc
    rw [← hBU']
    exact hBU3.mul hQU3
  -- 4. The Euler derivation decomposes as the logarithmic (divisor) part plus the summed
  --    bulk-derivative part, at the level of any series x.
  have hsum2_coeff : ∀ (s : Finset K)
      (y : K → TauCeti.SuperMvPowerSeries p (AlgHom.id ℙ ℙ)) (m : K →₀ ℕ),
      (∑ a ∈ s, y a).coeff m = ∑ a ∈ s, (y a).coeff m := by
    intro s y m
    induction s using Finset.induction with
    | empty => show (0 : TauCeti.SuperMvPowerSeries p (AlgHom.id ℙ ℙ)).coeff m = 0; rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      show (y a + ∑ a ∈ s, y a).coeff m = _
      rw [Finset.sum_insert ha, TauCeti.SuperMvPowerSeries.coeff_add, ih]
  have hδ_decomp : ∀ x : Rpow,
      rpowEulerDeriv p e x =
        (⟨fun d => TauCeti.SuperMvPowerSeries.C p (AlgHom.id ℙ ℙ)
            (PowerSeries.C (HahnSeries.C ((e d : ℂ)))) * x.coeff d,
          fun t => (x.finite_lt t).subset fun d hd =>
            ⟨fun hz => hd.1 (by rw [hz, mul_zero]), hd.2⟩⟩)
        + ∑ a : K,
            ((⟨fun d => TauCeti.SuperMvPowerSeries.pderiv p (AlgHom.id ℙ ℙ) a (x.coeff d),
              fun t => (x.finite_lt t).subset fun d hd =>
                ⟨fun hz => hd.1 (by rw [hz]; exact map_zero _), hd.2⟩⟩)
            * TauCeti.NovikovSeries.single 0
                (TauCeti.SuperMvPowerSeries.X p (AlgHom.id ℙ ℙ) a)) := by
    intro x
    obtain ⟨-, -, -, -, -, hδ_coeff⟩ := rpow_euler_derivation p e
    apply TauCeti.NovikovSeries.ext
    intro d
    have hlog : (⟨fun d' => TauCeti.SuperMvPowerSeries.C p (AlgHom.id ℙ ℙ)
          (PowerSeries.C (HahnSeries.C ((e d' : ℂ)))) * x.coeff d',
        fun t => (x.finite_lt t).subset fun d' hd =>
          ⟨fun hz => hd.1 (by rw [hz, mul_zero]), hd.2⟩⟩ : Rpow).coeff d =
        TauCeti.SuperMvPowerSeries.C p (AlgHom.id ℙ ℙ)
          (PowerSeries.C (HahnSeries.C ((e d : ℂ)))) * x.coeff d := rfl
    have hbkd : ∀ (a : K),
        (⟨fun d' => TauCeti.SuperMvPowerSeries.pderiv p (AlgHom.id ℙ ℙ) a (x.coeff d'),
          fun t => (x.finite_lt t).subset fun d' hd' =>
            ⟨fun hz => hd'.1 (by rw [hz]; exact map_zero _), hd'.2⟩⟩ : Rpow).coeff d =
          TauCeti.SuperMvPowerSeries.pderiv p (AlgHom.id ℙ ℙ) a (x.coeff d) := fun a => rfl
    have hbk : ∀ (a : K),
        ((⟨fun d' => TauCeti.SuperMvPowerSeries.pderiv p (AlgHom.id ℙ ℙ) a (x.coeff d'),
          fun t => (x.finite_lt t).subset fun d' hd' =>
            ⟨fun hz => hd'.1 (by rw [hz]; exact map_zero _), hd'.2⟩⟩ : Rpow)
          * TauCeti.NovikovSeries.single 0
              (TauCeti.SuperMvPowerSeries.X p (AlgHom.id ℙ ℙ) a)).coeff d =
        TauCeti.SuperMvPowerSeries.pderiv p (AlgHom.id ℙ ℙ) a (x.coeff d) *
          TauCeti.SuperMvPowerSeries.X p (AlgHom.id ℙ ℙ) a := fun a =>
      (TauCeti.NovikovSeries.coeff_mul_single_zero _ _ _).trans (by rw [hbkd a])
    apply TauCeti.SuperMvPowerSeries.ext
    funext m
    apply PowerSeries.ext
    intro n
    apply HahnSeries.ext
    funext k
    rw [hδ_coeff, TauCeti.NovikovSeries.coeff_add, TauCeti.SuperMvPowerSeries.coeff_add, hlog]
    have hA : (TauCeti.SuperMvPowerSeries.C p (AlgHom.id ℙ ℙ)
          (PowerSeries.C (HahnSeries.C ((e d : ℂ)))) * x.coeff d).coeff m =
        PowerSeries.C (HahnSeries.C ((e d : ℂ))) * (x.coeff d).coeff m :=
      TauCeti.SuperMvPowerSeries.coeff_C_mul _ _ _
    rw [hA]
    rw [TauCeti.NovikovSeries.coeff_sum]
    rw [Finset.sum_congr rfl (fun a _ => hbk a)]
    rw [hsum2_coeff]
    rw [sum_pderiv_mul_X_coeff]
    have hcast : ((Finsupp.degree m : ℕ) : ℙ)
        = PowerSeries.C ((Finsupp.degree m : ℕ) : LaurentSeries ℂ) :=
      (map_natCast PowerSeries.C (Finsupp.degree m)).symm
    rw [hcast]
    have hPadd : ∀ (φ ψ : ℙ) (n : ℕ), PowerSeries.coeff n (φ + ψ)
        = PowerSeries.coeff n φ + PowerSeries.coeff n ψ := fun _ _ _ => rfl
    rw [hPadd, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, HahnSeries.coeff_add]
    rw [show ((Finsupp.degree m : ℕ) : LaurentSeries ℂ)
        = HahnSeries.single 0 ((Finsupp.degree m : ℕ) : ℂ) from rfl]
    rw [HahnSeries.coeff_single_zero_mul]
    rw [HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul]
    rw [add_mul]
  -- 5. The two descendant equations of the child2 return, specialised to this blowup.
  let χ : (oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) →+ ℂ :=
    { toFun := fun C => ((ampleCurveEnergy X.structureMap ampleX C : ℝ) : ℂ)
      map_zero' := by simp
      map_add' := fun a b => by simp }
  have hχ : ∀ β, χ (mk β)
      = mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint X.over)) 2 ξ (cl β) := by
    intro β
    exact hξ β
  have hbulk := blowupDescendant_bulkEquation X I r hr codimension g deg p e bXt F hF0 hdegp hbp
    hFp ampleX rfl desc potential hdesc hpot
  have hdiv := blowupDescendant_divisorEquation X I r hr codimension g deg p e bXt F hF0 hdegp hbp
    hFp ampleX rfl desc potential hdesc hpot ξ χ hχ
  dsimp only at hbulk hdiv
  -- 6. The cup matrix over the power rings, and the evaluation of `χ` on classes.
  have hχval : ∀ d : DX, χ d.val = ((e d : ℂ)) := fun d => rfl
  let zinvPow : Rpow := TauCeti.NovikovSeries.single 0
    (TauCeti.SuperMvPowerSeries.C p (AlgHom.id ℙ ℙ) PowerSeries.X)
  let cupPow : Matrix K K Rpow := Matrix.of fun i j =>
    TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p (AlgHom.id ℙ ℙ)
        (PowerSeries.C (HahnSeries.C (bXt.repr (ordinaryCohomologyPullback ℂ
          (Point.continuousMap (Over.homMk I.blowUpπ rfl : Xt.over ⟶ X.over))
          (DirectSum.of _ 2 ξ) * bXt j) i))))
  let logD : Rpow → Rpow := fun x =>
    ⟨fun d => TauCeti.SuperMvPowerSeries.C p (AlgHom.id ℙ ℙ)
        (PowerSeries.C (HahnSeries.C ((e d : ℂ)))) * x.coeff d,
      fun t => (x.finite_lt t).subset fun d hd =>
        ⟨fun hz => hd.1 (by rw [hz, mul_zero]), hd.2⟩⟩
  let bulkX (a : K) : Rpow := TauCeti.NovikovSeries.single 0
    (TauCeti.SuperMvPowerSeries.X p (AlgHom.id ℙ ℙ) a)
  let bulkD (a : K) (x : Rpow) : Rpow :=
    ⟨fun d => TauCeti.SuperMvPowerSeries.pderiv p (AlgHom.id ℙ ℙ) a (x.coeff d),
      fun t => (x.finite_lt t).subset fun d hd =>
        ⟨fun hz => hd.1 (by rw [hz]; exact map_zero _), hd.2⟩⟩
  have hdiv_pow : desc.map logD + (cupPow * desc).map (fun x => zinvPow * x) =
      (desc * (cupPow + potential.map logD)).map (fun x => zinvPow * x) := by
    simpa only [cupPow, zinvPow, logD, hχval] using hdiv
  -- 7. Entry-level forms of the two descendant equations.
  have hbulk_entry : ∀ (a : K) (i j : K),
      (⟨fun d => TauCeti.SuperMvPowerSeries.pderiv p (AlgHom.id ℙ ℙ) a ((desc i j).coeff d),
        fun t => ((desc i j).finite_lt t).subset fun d hd =>
          ⟨fun hz => hd.1 (by rw [hz]; exact map_zero _), hd.2⟩⟩ : Rpow) =
      TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p (AlgHom.id ℙ ℙ) PowerSeries.X) *
        (desc * (potential.map fun x =>
          (⟨fun d => TauCeti.SuperMvPowerSeries.pderiv p (AlgHom.id ℙ ℙ) a (x.coeff d),
            fun t => (x.finite_lt t).subset fun d hd =>
              ⟨fun hz => hd.1 (by rw [hz]; exact map_zero _), hd.2⟩⟩ : Rpow))) i j := by
    intro a i j
    exact congrArg (fun M : Matrix K K Rpow => M i j) (hbulk a)

  -- 8. Summing the bulk equations over the bulk labels.
  have hbulk_sum : desc.map (fun x => ∑ a : K, bulkD a x * bulkX a) =
      (desc * (potential.map fun x => ∑ a : K, bulkD a x * bulkX a)).map
        (fun x => zinvPow * x) := by
    apply Matrix.ext
    intro ii jj
    have hstep : ∀ a : K, bulkD a (desc ii jj) * bulkX a =
        zinvPow * ∑ l : K, desc ii l * (bulkD a (potential l jj) * bulkX a) := by
      intro a
      have hb : bulkD a (desc ii jj) =
          zinvPow * (desc * potential.map (bulkD a)) ii jj := by
        simpa only [bulkD, zinvPow] using hbulk_entry a ii jj
      rw [hb, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      simp only [Matrix.map_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_assoc zinvPow (desc ii l * bulkD a (potential l jj)) (bulkX a),
        mul_assoc (desc ii l) (bulkD a (potential l jj)) (bulkX a)]
    change (∑ a : K, bulkD a (desc ii jj) * bulkX a) =
      zinvPow * ∑ l : K, desc ii l *
        (∑ a : K, bulkD a (potential l jj) * bulkX a)
    rw [Finset.sum_congr rfl fun a _ => hstep a]
    have hL : (∑ a : K, zinvPow * ∑ l : K, desc ii l *
        (bulkD a (potential l jj) * bulkX a)) =
      ∑ a : K, ∑ l : K, zinvPow * (desc ii l *
        (bulkD a (potential l jj) * bulkX a)) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
    have hR : zinvPow * ∑ l : K, desc ii l *
        (∑ a : K, bulkD a (potential l jj) * bulkX a) =
      ∑ l : K, ∑ a : K, zinvPow * (desc ii l *
        (bulkD a (potential l jj) * bulkX a)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.mul_sum]
    rw [hL, Finset.sum_comm, ← hR]
  -- 10. The Euler derivation equations.
  obtain ⟨hδ_add, hδ_zero, hδ_one, hδ_mul, hδ_orig, hδ_coeff_gen⟩ :=
    rpow_euler_derivation p e
  have hδ_coeff : ∀ (x : Rpow) (d : DX) (m : K →₀ ℕ) (k : ℤ) (n : ℕ),
      coefPow (rpowEulerDeriv p e x) d m k n = euler d m * coefPow x d m k n := by
    intro x d m k n
    simpa only [coefPow, euler] using hδ_coeff_gen x d m k n
  have hδ_decomp' : ∀ x : Rpow, rpowEulerDeriv p e x =
      logD x + ∑ a : K, bulkD a x * bulkX a := by
    intro x
    simpa only [logD, bulkD, bulkX] using hδ_decomp x
  have hmap_zinv_add : ∀ (A B : Matrix K K Rpow),
      (A + B).map (fun x => zinvPow * x) =
        A.map (fun x => zinvPow * x) + B.map (fun x => zinvPow * x) := by
    intro A B
    apply Matrix.ext
    intro ii jj
    simp only [Matrix.map_apply, Matrix.add_apply, mul_add]
  have hdesc_δ : desc.map (rpowEulerDeriv p e) =
      desc.map logD + desc.map (fun x => ∑ a : K, bulkD a x * bulkX a) := by
    apply Matrix.ext
    intro ii jj
    simp only [Matrix.map_apply, Matrix.add_apply]
    exact hδ_decomp' (desc ii jj)
  have hpot_δ : potential.map (rpowEulerDeriv p e) =
      potential.map logD + potential.map (fun x => ∑ a : K, bulkD a x * bulkX a) := by
    apply Matrix.ext
    intro ii jj
    simp only [Matrix.map_apply, Matrix.add_apply]
    exact hδ_decomp' (potential ii jj)
  have hsd : desc.map (rpowEulerDeriv p e) +
      (cupPow * desc).map (fun x => zinvPow * x) =
      (desc * (cupPow + potential.map (rpowEulerDeriv p e))).map
        (fun x => zinvPow * x) := by
    have hrhs : (desc * (cupPow + potential.map (rpowEulerDeriv p e))).map
        (fun x => zinvPow * x) =
        (desc * (cupPow + potential.map logD)).map (fun x => zinvPow * x) +
        (desc * potential.map (fun x => ∑ a : K, bulkD a x * bulkX a)).map
          (fun x => zinvPow * x) := by
      rw [hpot_δ, ← add_assoc cupPow (potential.map logD)
        (potential.map fun x => ∑ a : K, bulkD a x * bulkX a)]
      rw [Matrix.mul_add, hmap_zinv_add]
    calc
      desc.map (rpowEulerDeriv p e) + (cupPow * desc).map (fun x => zinvPow * x)
          = (desc.map logD + desc.map (fun x => ∑ a : K, bulkD a x * bulkX a)) +
              (cupPow * desc).map (fun x => zinvPow * x) := by rw [hdesc_δ]
      _ = (desc.map logD + (cupPow * desc).map (fun x => zinvPow * x)) +
              desc.map (fun x => ∑ a : K, bulkD a x * bulkX a) := by
            rw [add_assoc, add_comm (desc.map (fun x => ∑ a : K, bulkD a x * bulkX a))
              ((cupPow * desc).map (fun x => zinvPow * x)), ← add_assoc]
      _ = (desc * (cupPow + potential.map logD)).map (fun x => zinvPow * x) +
              (desc * potential.map (fun x => ∑ a : K, bulkD a x * bulkX a)).map
                (fun x => zinvPow * x) := by rw [hdiv_pow, hbulk_sum]
      _ = (desc * (cupPow + potential.map (rpowEulerDeriv p e))).map
              (fun x => zinvPow * x) := hrhs.symm
  -- 11. Transport the quantum differential equation to the normalized ratio.
  have hBU_map : IsUnit (desc.map fun a : Rpow =>
      (TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p (AlgHom.id ℙ ℙ) ((a.coeff 0).coeff 0)) : Rpow)) := by
    simpa only [B, originPow] using hBU3
  have hδ_origin : ∀ a : Rpow,
      rpowEulerDeriv p e (TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p (AlgHom.id ℙ ℙ) ((a.coeff 0).coeff 0)) : Rpow) = 0 := by
    intro a
    apply TauCeti.NovikovSeries.ext
    intro d
    apply TauCeti.SuperMvPowerSeries.ext
    funext m
    apply PowerSeries.ext
    intro n
    apply HahnSeries.ext
    funext k
    set x : Rpow := (TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p (AlgHom.id ℙ ℙ) ((a.coeff 0).coeff 0)) : Rpow) with hx_def
    rw [hδ_coeff_gen x d m k n]
    by_cases hd : d = 0
    · subst hd
      by_cases hm : m = 0
      · subst hm
        have hfac : ((e (0 : DX) : ℂ) + ((Finsupp.degree (0 : K →₀ ℕ) : ℕ) : ℂ)) = 0 := by
          simp [map_zero e]
        rw [hfac, zero_mul]
        simp
      · have hxcoeff : x.coeff 0 = TauCeti.SuperMvPowerSeries.C p (AlgHom.id ℙ ℙ)
            ((a.coeff 0).coeff 0) := by
          rw [hx_def, TauCeti.NovikovSeries.coeff_single]
          exact Pi.single_eq_same 0 _
        have hx0 : (x.coeff 0).coeff m = 0 := by
          rw [hxcoeff]
          exact TauCeti.SuperMvPowerSeries.coeff_C_of_ne_zero hm _
        rw [hx0]
        simp
    · have hxd : x.coeff d = 0 := by
        change ((TauCeti.NovikovSeries.single 0
          (TauCeti.SuperMvPowerSeries.C p (AlgHom.id ℙ ℙ) ((a.coeff 0).coeff 0)) : Rpow)).coeff d = 0
        rw [TauCeti.NovikovSeries.coeff_single, Pi.single_apply, if_neg hd]
      rw [hxd]
      simp
  have hcomm : cupPow * desc.map originPow = desc.map originPow * cupPow := by
    have hc := normalizedBlowupOrigin_cup_comm X I r hr codimension g deg p e bXt F hF0 desc hdesc ξ
    simpa only [cupPow, originPow] using hc
  have transport := originRatio_intertwines_and_solves p e desc potential cupPow
  have hdec : (fun a b : K => LinearOrder.toDecidableEq a b) =
      (inferInstanceAs (DecidableEq (Idx(ιX,ιZ,r)))) := Subsingleton.elim _ _
  rw [hdec] at transport
  have hQeq := (transport (rpowEulerDeriv p e) id hδ_add hδ_zero hδ_one hδ_mul
    hδ_origin hBU_map hdescU hcomm).2 hsd
  let P : Matrix K K Rpow := potential.map (rpowEulerDeriv p e)
  have hP_pow0 : ∀ (ii jj : K) (d : DX) (m : K →₀ ℕ) (k : ℤ) (n : ℕ), 0 < n →
      coefPow (P ii jj) d m k n = 0 := by
    intro ii jj d m k n hn
    change coefPow (rpowEulerDeriv p e (potential ii jj)) d m k n = 0
    rw [hδ_coeff (potential ii jj) d m k n, hpot ii jj d m k n,
      if_neg (Nat.ne_of_gt hn), mul_zero]
  have hP_zero : ∀ (ii jj : K) (d : DX) (m : K →₀ ℕ) (k : ℤ),
      coefPow (P ii jj) d m k 0 = euler d m * coefPow (desc ii jj) d m k 1 := by
    intro ii jj d m k
    change coefPow (rpowEulerDeriv p e (potential ii jj)) d m k 0 = _
    rw [hδ_coeff (potential ii jj) d m k 0, hpot ii jj d m k 0, if_pos rfl]
  -- 12. Coefficient extraction on sums and differences in both coefficient rings.
  have hcoef_add : ∀ (d : DX) (m : K →₀ ℕ) (k z : ℤ) (a b : R),
      coef (a + b) d m k z = coef a d m k z + coef b d m k z := by
    intro d m k z a b
    dsimp only [coef]
    rw [TauCeti.NovikovSeries.coeff_add, TauCeti.SuperMvPowerSeries.coeff_add,
      HahnSeries.coeff_add, AddMonoidAlgebra.coeff_add]
    rfl
  have hcoef_sub : ∀ (d : DX) (m : K →₀ ℕ) (k z : ℤ) (a b : R),
      coef (a - b) d m k z = coef a d m k z - coef b d m k z := by
    intro d m k z a b
    dsimp only [coef]
    rw [TauCeti.NovikovSeries.coeff_sub, TauCeti.SuperMvPowerSeries.coeff_sub,
      HahnSeries.coeff_sub, AddMonoidAlgebra.coeff_sub]
    rfl
  have hsum_coef : ∀ (s : Finset K) (F : K → R) (d : DX) (m : K →₀ ℕ) (k z : ℤ),
      coef (∑ l ∈ s, F l) d m k z = ∑ l ∈ s, coef (F l) d m k z := by
    intro s F d m k z
    induction s using Finset.induction with
    | empty => simp [coef]
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha,
          hcoef_add d m k z (F a) (∑ l ∈ s, F l), ih]
  have hcoefPow_add : ∀ (d : DX) (m : K →₀ ℕ) (k : ℤ) (n : ℕ) (a b : Rpow),
      coefPow (a + b) d m k n = coefPow a d m k n + coefPow b d m k n := by
    intro d m k n a b
    dsimp only [coefPow]
    rw [TauCeti.NovikovSeries.coeff_add, TauCeti.SuperMvPowerSeries.coeff_add]
    change (PowerSeries.coeff n ((a.coeff d).coeff m + (b.coeff d).coeff m)).coeff k =
      (PowerSeries.coeff n ((a.coeff d).coeff m)).coeff k +
        (PowerSeries.coeff n ((b.coeff d).coeff m)).coeff k
    rw [map_add (PowerSeries.coeff n), HahnSeries.coeff_add]
  have hsum_coefPow : ∀ (s : Finset K) (F : K → Rpow) (d : DX) (m : K →₀ ℕ)
      (k : ℤ) (n : ℕ),
      coefPow (∑ l ∈ s, F l) d m k n = ∑ l ∈ s, coefPow (F l) d m k n := by
    intro s F d m k n
    induction s using Finset.induction with
    | empty => simp [coefPow]
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha,
          hcoefPow_add d m k n (F a) (∑ l ∈ s, F l), ih]
  -- 13. The cup and potential expansions, and the matrix product with a right constant.
  have hCres' := hCres
  dsimp only [resBlowup] at hCres'
  obtain ⟨hCloop, hCcoef⟩ := hCres'
  have hCcoef_loop : ∀ (ii jj : K) (d : DX) (m : K →₀ ℕ) (k z : ℤ), z ≠ 0 →
      coef (C ii jj) d m k z = 0 := by
    simpa only [loopConst] using hCloop
  have hU_exp := hU
  dsimp only [expansion] at hU_exp
  have hconst_coeff : ∀ (ii jj : K) (d : DX) (m : K →₀ ℕ) (k z : ℤ),
      coef ((constMatrix cupBlowup) ii jj) d m k z =
        if d = 0 then (if m = 0 then (if k = 0 then (if z = 0 then cupBlowup ii jj else 0) else 0) else 0) else 0 := by
    intro ii jj d m k z
    dsimp only [coef, constMatrix, cupBlowup, Matrix.of_apply]
    rw [TauCeti.NovikovSeries.coeff_single, Pi.single_apply]
    by_cases hd : d = 0
    · simp only [if_pos hd]
      rw [TauCeti.SuperMvPowerSeries.coeff_C]
      by_cases hm : m = 0
      · simp only [if_pos hm]
        rw [HahnSeries.C_apply, HahnSeries.coeff_single]
        by_cases hk : k = 0
        · simp only [if_pos hk]
          rw [LaurentPolynomial.C_apply]
        · simp only [if_neg hk]
          rw [AddMonoidAlgebra.coeff_zero]
          rfl
      · simp only [if_neg hm]
        rw [HahnSeries.coeff_zero, AddMonoidAlgebra.coeff_zero]
        rfl
    · simp only [if_neg hd]
      rw [TauCeti.SuperMvPowerSeries.coeff_zero, HahnSeries.coeff_zero,
        AddMonoidAlgebra.coeff_zero]
      rfl
  have hcupPow_coeff : ∀ (ii jj : K) (d : DX) (m : K →₀ ℕ) (k : ℤ) (n : ℕ),
      coefPow (cupPow ii jj) d m k n =
        if d = 0 then (if m = 0 then (if n = 0 then (if k = 0 then cupBlowup ii jj else 0) else 0) else 0) else 0 := by
    intro ii jj d m k n
    dsimp only [coefPow, cupPow, cupBlowup, Matrix.of_apply]
    rw [TauCeti.NovikovSeries.coeff_single, Pi.single_apply]
    by_cases hd : d = 0
    · simp only [if_pos hd]
      rw [TauCeti.SuperMvPowerSeries.coeff_C]
      by_cases hm : m = 0
      · simp only [if_pos hm]
        rw [PowerSeries.coeff_C]
        by_cases hn : n = 0
        · simp only [if_pos hn]
          rw [HahnSeries.C_apply, HahnSeries.coeff_single]
          by_cases hk : k = 0
          · simp only [if_pos hk]
          · simp only [if_neg hk]
        · simp only [if_neg hn]
          rw [HahnSeries.coeff_zero]
      · simp only [if_neg hm]
        rw [map_zero, HahnSeries.coeff_zero]
    · simp only [if_neg hd]
      rw [TauCeti.SuperMvPowerSeries.coeff_zero, map_zero, HahnSeries.coeff_zero]
  have exp_cupMat : ∀ (ii jj : K) (d : DX) (m : K →₀ ℕ) (k z : ℤ),
      coef ((constMatrix cupBlowup) ii jj) d m k z =
        if z ≤ 0 then coefPow (cupPow ii jj) d m k (-z).toNat else 0 := by
    intro ii jj d m k z
    rw [hconst_coeff ii jj d m k z, hcupPow_coeff ii jj d m k (-z).toNat]
    by_cases hzle : z ≤ 0
    · rw [if_pos hzle]
      have hn0_iff : (-z).toNat = 0 ↔ z = 0 := by
        constructor
        · intro h0
          by_contra hne
          have hneg : z < 0 := lt_of_le_of_ne hzle hne
          have hpos : 0 < (-z).toNat := by omega
          omega
        · intro h0; subst h0; rfl
      by_cases hz : z = 0
      · have hn0 : (-z).toNat = 0 := hn0_iff.mpr hz
        simp only [if_pos hz, if_pos hn0]
      · have hn0 : (-z).toNat ≠ 0 := fun h => hz (hn0_iff.mp h)
        simp only [if_neg hz, if_neg hn0]
        split_ifs <;> rfl
    · rw [if_neg hzle]
      have hzne : z ≠ 0 := by omega
      simp only [if_neg hzne]
      split_ifs <;> rfl
  have exp_C : ∀ (ii jj : K) (d : DX) (m : K →₀ ℕ) (k z : ℤ),
      coef (C ii jj) d m k z =
        if z ≤ 0 then coefPow (P ii jj) d m k (-z).toNat else 0 := by
    intro ii jj d m k z
    by_cases hz : z = 0
    · subst hz
      rw [if_pos le_rfl]
      have h0 : (-(0 : ℤ)).toNat = 0 := rfl
      rw [h0, hCcoef ii jj d m k, ← hP_zero ii jj d m k]
    · by_cases hzle : z ≤ 0
      · have hpos : 0 < (-z).toNat := by omega
        rw [if_pos hzle, hCcoef_loop ii jj d m k z hz,
          hP_pow0 ii jj d m k (-z).toNat hpos]
      · rw [if_neg hzle, hCcoef_loop ii jj d m k z hz]
  have hK_add_C_exp : ∀ (ii jj : K) (d : DX) (m : K →₀ ℕ) (k z : ℤ),
      coef ((constMatrix cupBlowup + C) ii jj) d m k z =
        if z ≤ 0 then coefPow ((cupPow + P) ii jj) d m k (-z).toNat else 0 := by
    intro ii jj d m k z
    have h1 := exp_cupMat ii jj d m k z
    have h2 := exp_C ii jj d m k z
    have hl : coef ((constMatrix cupBlowup + C) ii jj) d m k z =
        coef ((constMatrix cupBlowup) ii jj) d m k z + coef (C ii jj) d m k z := by
      have := hcoef_add d m k z ((constMatrix cupBlowup) ii jj) (C ii jj)
      simpa only [Matrix.add_apply] using this
    have hr : coefPow ((cupPow + P) ii jj) d m k (-z).toNat =
        coefPow (cupPow ii jj) d m k (-z).toNat +
          coefPow (P ii jj) d m k (-z).toNat := by
      have := hcoefPow_add d m k (-z).toNat (cupPow ii jj) (P ii jj)
      simpa only [Matrix.add_apply] using this
    rw [hl, h1, h2, hr]
    by_cases hz : z ≤ 0 <;> simp [hz]
  have hcupPow_pow0 : ∀ (ii jj : K) (d : DX) (m : K →₀ ℕ) (k : ℤ) (n : ℕ), 0 < n →
      coefPow (cupPow ii jj) d m k n = 0 := by
    intro ii jj d m k n hn
    rw [hcupPow_coeff ii jj d m k n]
    have hn0 : n ≠ 0 := Nat.ne_of_gt hn
    by_cases hd : d = 0
    · by_cases hm : m = 0
      · simp only [if_pos hd, if_pos hm, if_neg hn0]
      · simp only [if_pos hd, if_neg hm]
    · simp only [if_neg hd]
  have hcupP_pow0 : ∀ (ii jj : K) (d : DX) (m : K →₀ ℕ) (k : ℤ) (n : ℕ), 0 < n →
      coefPow ((cupPow + P) ii jj) d m k n = 0 := by
    intro ii jj d m k n hn
    rw [show ((cupPow + P) ii jj) = cupPow ii jj + P ii jj from rfl,
      hcoefPow_add d m k n (cupPow ii jj) (P ii jj),
      hcupPow_pow0 ii jj d m k n hn, hP_pow0 ii jj d m k n hn, add_zero]
  have mul_expansion : ∀ (A B : Matrix K K R) (AP BP : Matrix K K Rpow),
      (∀ ii jj d m k z, coef (A ii jj) d m k z =
        if z ≤ 0 then coefPow (AP ii jj) d m k (-z).toNat else 0) →
      (∀ ii jj d m k z, coef (B ii jj) d m k z =
        if z ≤ 0 then coefPow (BP ii jj) d m k (-z).toNat else 0) →
      (∀ ii jj d m k n, 0 < n → coefPow (BP ii jj) d m k n = 0) →
      ∀ ii jj d m k z, coef ((A * B) ii jj) d m k z =
        if z ≤ 0 then coefPow ((AP * BP) ii jj) d m k (-z).toNat else 0 := by
    intro A B AP BP hA hB hBP ii jj d m k z
    rw [Matrix.mul_apply]
    rw [hsum_coef Finset.univ (fun l => A ii l * B l jj) d m k z]
    have hR : coefPow ((AP * BP) ii jj) d m k (-z).toNat =
        ∑ l : K, coefPow ((AP ii l) * (BP l jj)) d m k (-z).toNat := by
      rw [Matrix.mul_apply]
      exact hsum_coefPow Finset.univ (fun l => AP ii l * BP l jj) d m k (-z).toNat
    rw [hR]
    by_cases hz : z ≤ 0
    · rw [if_pos hz]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hsc := expansion_mul_right_const p e (A ii l) (B l jj) (AP ii l) (BP l jj)
        (hA ii l) (hB l jj) (fun d' m' k' n hn => hBP l jj d' m' k' n hn)
      dsimp only [coef, coefPow]
      rw [hsc d m k z, if_pos hz]
    · rw [if_neg hz]
      refine Finset.sum_eq_zero fun l _ => ?_
      have hsc := expansion_mul_right_const p e (A ii l) (B l jj) (AP ii l) (BP l jj)
        (hA ii l) (hB l jj) (fun d' m' k' n hn => hBP l jj d' m' k' n hn)
      dsimp only [coef, coefPow]
      rw [hsc d m k z, if_neg hz]
  -- 14. Expansions of the two products in the goal.
  have hUKC := mul_expansion U (constMatrix cupBlowup + C) (Ring.inverse B * desc)
    (cupPow + P) hU_exp hK_add_C_exp hcupP_pow0
  have hKU_coef : ∀ (ii jj : K) (d : DX) (m : K →₀ ℕ) (k z : ℤ),
      coef ((constMatrix cupBlowup * U) ii jj) d m k z =
        ∑ l : K, cupBlowup ii l * coef (U l jj) d m k z := by
    intro ii jj d m k z
    rw [Matrix.mul_apply]
    rw [hsum_coef Finset.univ (fun l => (constMatrix cupBlowup ii l) * U l jj) d m k z]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hc : constMatrix cupBlowup ii l = TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p
          (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
            (LaurentSeries (LaurentPolynomial ℂ)))
          (HahnSeries.C (LaurentPolynomial.C (cupBlowup ii l)))) := rfl
    change coef ((constMatrix cupBlowup ii l) * U l jj) d m k z = _
    dsimp only [coef]
    rw [hc, TauCeti.NovikovSeries.coeff_single_zero_mul,
      TauCeti.SuperMvPowerSeries.coeff_C_mul, HahnSeries.C_apply,
      HahnSeries.coeff_single_mul, sub_zero, LaurentPolynomial.coeff_C_mul]
  have hcupQ_coef : ∀ (ii jj : K) (d : DX) (m : K →₀ ℕ) (k : ℤ) (n : ℕ),
      coefPow ((cupPow * (Ring.inverse B * desc)) ii jj) d m k n =
        ∑ l : K, cupBlowup ii l *
          coefPow ((Ring.inverse B * desc) l jj) d m k n := by
    intro ii jj d m k n
    rw [Matrix.mul_apply]
    rw [hsum_coefPow Finset.univ
      (fun l => cupPow ii l * (Ring.inverse B * desc) l jj) d m k n]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hc : cupPow ii l = TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p (AlgHom.id ℙ ℙ)
          (PowerSeries.C (HahnSeries.C (cupBlowup ii l)))) := rfl
    change coefPow (cupPow ii l * (Ring.inverse B * desc) l jj) d m k n = _
    dsimp only [coefPow]
    rw [hc, TauCeti.NovikovSeries.coeff_single_zero_mul,
      TauCeti.SuperMvPowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero]
  -- 15. Coefficient form of the transported quantum differential equation.
  have hshift : ∀ (x : Rpow) (d : DX) (m : K →₀ ℕ) (k : ℤ) (n : ℕ),
      coefPow (zinvPow * x) d m k n =
        if n = 0 then 0 else coefPow x d m k (n - 1) := by
    intro x d m k n
    dsimp only [coefPow, zinvPow]
    rw [TauCeti.NovikovSeries.coeff_single_zero_mul,
      TauCeti.SuperMvPowerSeries.coeff_C_mul]
    by_cases hn : n = 0
    · subst hn
      rw [PowerSeries.coeff_zero_X_mul]
      rfl
    · obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [PowerSeries.coeff_succ_X_mul, if_neg (Nat.succ_ne_zero n')]
      simp
  have hQeq_entry : ∀ ii jj : K,
      rpowEulerDeriv p e ((Ring.inverse B * desc) ii jj) +
        zinvPow * ((cupPow * (Ring.inverse B * desc)) ii jj) =
      zinvPow * (((Ring.inverse B * desc) * (cupPow + P)) ii jj) := by
    intro ii jj
    have h := congrArg (fun M : Matrix K K Rpow => M ii jj) hQeq
    simpa only [Matrix.add_apply, Matrix.map_apply, P, B, originPow] using h
  have hQeq_coeff : ∀ (ii jj : K) (d : DX) (m : K →₀ ℕ) (k : ℤ) (n : ℕ),
      euler d m * coefPow ((Ring.inverse B * desc) ii jj) d m k n +
        (if n = 0 then 0 else
          coefPow ((cupPow * (Ring.inverse B * desc)) ii jj) d m k (n - 1)) =
      (if n = 0 then 0 else
        coefPow (((Ring.inverse B * desc) * (cupPow + P)) ii jj) d m k (n - 1)) := by
    intro ii jj d m k n
    have h := congrArg (fun x : Rpow => coefPow x d m k n) (hQeq_entry ii jj)
    rw [hcoefPow_add d m k n (rpowEulerDeriv p e ((Ring.inverse B * desc) ii jj))
      (zinvPow * ((cupPow * (Ring.inverse B * desc)) ii jj))] at h
    rw [hδ_coeff ((Ring.inverse B * desc) ii jj) d m k n,
      hshift ((cupPow * (Ring.inverse B * desc)) ii jj) d m k n,
      hshift (((Ring.inverse B * desc) * (cupPow + P)) ii jj) d m k n] at h
    exact h
  -- 16. Read the coefficient identity at the loop degree in the goal.
  by_cases hzneg : z ≤ -1
  · set n : ℕ := (-z).toNat with hn
    have hn_cast : (n : ℤ) = -z := by
      rw [hn]
      exact Int.toNat_of_nonneg (by omega)
    have hnpos : 0 < n := by omega
    have hm0 : (-(z + 1)).toNat = n - 1 := by
      have h1 : ((n - 1 : ℕ) : ℤ) = -(z + 1) := by
        have hle : 1 ≤ n := by omega
        rw [Nat.cast_sub hle, hn_cast]
        push_cast
        omega
      rw [← h1, Int.toNat_natCast]
    have hQ := hQeq_coeff i j d m k n
    simp only [if_neg (Nat.ne_of_gt hnpos)] at hQ
    have hQ' : euler d m * coefPow ((Ring.inverse B * desc) i j) d m k n =
        coefPow (((Ring.inverse B * desc) * (cupPow + P)) i j) d m k (n - 1) -
          coefPow ((cupPow * (Ring.inverse B * desc)) i j) d m k (n - 1) := by
      exact eq_sub_of_add_eq hQ
    rw [hU_exp i j d m k z, if_pos (by omega : z ≤ 0), ← hn]
    have hsub : coef ((U * (constMatrix cupBlowup + C) -
        constMatrix cupBlowup * U) i j) d m k (z + 1) =
        coef ((U * (constMatrix cupBlowup + C)) i j) d m k (z + 1) -
          coef ((constMatrix cupBlowup * U) i j) d m k (z + 1) := by
      have := hcoef_sub d m k (z + 1)
        ((U * (constMatrix cupBlowup + C)) i j) ((constMatrix cupBlowup * U) i j)
      simpa only [Matrix.sub_apply] using this
    rw [hsub, hUKC i j d m k (z + 1), if_pos (by omega : z + 1 ≤ 0), hm0,
      hKU_coef i j d m k (z + 1)]
    -- Need show ∑ l cup * coef U = coefPow (cupPow * Q) at n-1
    have hKU_sum : (∑ l : K, cupBlowup i l * coef (U l j) d m k (z + 1)) =
        coefPow ((cupPow * (Ring.inverse B * desc)) i j) d m k (n - 1) := by
      rw [hcupQ_coef i j d m k (n - 1)]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hU_exp l j d m k (z + 1), if_pos (by omega : z + 1 ≤ 0), hm0]
    rw [hKU_sum, hQ']
  · -- z ≥ 0
    by_cases hz0 : z = 0
    · subst z
      have hQ := hQeq_coeff i j d m k 0
      simp only [↓reduceIte, add_zero] at hQ
      rw [hU_exp i j d m k 0, if_pos le_rfl]
      have h0 : (-(0 : ℤ)).toNat = 0 := rfl
      rw [h0, hQ]
      simp only [zero_add]
      have hsub : coef ((U * (constMatrix cupBlowup + C) -
          constMatrix cupBlowup * U) i j) d m k 1 =
          coef ((U * (constMatrix cupBlowup + C)) i j) d m k 1 -
            coef ((constMatrix cupBlowup * U) i j) d m k 1 := by
        have := hcoef_sub d m k 1
          ((U * (constMatrix cupBlowup + C)) i j) ((constMatrix cupBlowup * U) i j)
        simpa only [Matrix.sub_apply] using this
      rw [hsub, hUKC i j d m k 1, if_neg (by omega : ¬ (1 : ℤ) ≤ 0),
        hKU_coef i j d m k 1]
      have hU0 : ∀ l : K, coef (U l j) d m k 1 = 0 := by
        intro l
        rw [hU_exp l j d m k 1, if_neg (by omega : ¬ (1 : ℤ) ≤ 0)]
      simp only [hU0, mul_zero, Finset.sum_const_zero, sub_zero]
    · have hzpos : 0 < z := by omega
      rw [hU_exp i j d m k z, if_neg (by omega : ¬ z ≤ 0), mul_zero]
      have hsub : coef ((U * (constMatrix cupBlowup + C) -
          constMatrix cupBlowup * U) i j) d m k (z + 1) =
          coef ((U * (constMatrix cupBlowup + C)) i j) d m k (z + 1) -
            coef ((constMatrix cupBlowup * U) i j) d m k (z + 1) := by
        have := hcoef_sub d m k (z + 1)
          ((U * (constMatrix cupBlowup + C)) i j) ((constMatrix cupBlowup * U) i j)
        simpa only [Matrix.sub_apply] using this
      rw [hsub, hUKC i j d m k (z + 1), if_neg (by omega : ¬ z + 1 ≤ 0),
        hKU_coef i j d m k (z + 1)]
      have hU0 : ∀ l : K, coef (U l j) d m k (z + 1) = 0 := by
        intro l
        rw [hU_exp l j d m k (z + 1), if_neg (by omega : ¬ z + 1 ≤ 0)]
      simp only [hU0, mul_zero, Finset.sum_const_zero, sub_zero]

end HodgeAtoms
