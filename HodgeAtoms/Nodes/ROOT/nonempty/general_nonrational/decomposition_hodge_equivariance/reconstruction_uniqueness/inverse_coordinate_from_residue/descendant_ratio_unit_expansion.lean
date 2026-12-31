module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation
public import HodgeAtoms.Nodes.«def».iritani.coordinate_inverse
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_connection_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.descendant_ratio_unit_expansion.existence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.descendant_ratio_unit_expansion.algebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.descendant_ratio_unit_expansion.unit_column
import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes.degree
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite
import Mathlib.Tactic.Ring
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

/-- After the actual blowup Novikov base change, dividing the geometric fundamental solution by its exceptional origin gives unit column 1 + u/z to first order for any source coordinate at the joint origin. The fundamental solution exists at every even source coordinate, that is, when a monomial occurs in the i-th coordinate only if it has the parity of the i-th class. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.descendant_ratio_unit_expansion"]
theorem descendantRatioUnitExpansion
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
    -- sign between the variables on the right (matrix entries) and on the left (coordinates)
    let sgn (m : K →₀ ℕ) (i : K) : ℂ := (-1) ^ (TauCeti.oddDegree p m * (p i).val)
    let blowSol := IsDescendantPowerSeriesEvaluation Xt bXt deg p DX e
      (fun d => ((ex.2.1 d).1, s * (ex.2.1 d).2 2)) (fun _ => 1)
    let actual := IritaniReconstructionInputSeries X I r hr codimension g ampleX ampleW h bX bZ hUnitX hUnitZ frame P one hOne hP bXt
    (∀ i, bXt i = finiteSliceKirwanClasses X I r hr codimension g h bX bZ ux uz i) →
    ∀ (u : K → S₀), (∀ i, ((u i).coeff 0).coeff 0 = 0) →
    ((∀ i d m, ((u i).coeff d).coeff m ≠ 0 → (TauCeti.oddDegree p m : ZMod 2) = p i) →
      ∃ desc, blowSol u desc) ∧ ∀ desc, blowSol u desc →
    let B := desc.map originPow
    let U := Ring.inverse B * desc
    IsUnit B ∧
    (∀ i d m k, ∑ j, coefPow (U i j) d m k 0 * bXt.repr 1 j =
      if d = 0 ∧ m = 0 ∧ k = 0 then bXt.repr 1 i else 0) ∧
    (∀ i d m k, ∑ j, coefPow (U i j) d m k 1 * bXt.repr 1 j =
      sgn m i * (((u i).coeff d).coeff m).coeff k) := by
  intro K IX IZ DX e p S₀ R ux uz origin scalar coef neg pos norm unit Xt deg stride s ex
    Rpow originPow coefPow sgn blowSol actual hbasis u hu0
  refine ⟨?_, ?_⟩
  · intro hEven
    exact descendantRatioUnitExpansion_exists X I r hr codimension g ampleX h bX bZ hUnitX
      hUnitZ bXt hbasis u hu0 hEven
  · intro desc hdesc B U
    let VXt : ℕ → Type := fun q => Hℂ (TopCat.of (ComplexPoint Xt.over)) q
    let δ : K → ℕ := Sum.elim (fun i => i.1) (fun i => 2 * i.2.1.val + i.1 + 2)
    have hbXth : ∀ a, ∃ x, bXt a = DirectSum.of VXt (δ a) x := by
      intro a
      refine ⟨(bXt a) (δ a), ?_⟩
      ext q
      by_cases hq : q = δ a
      · subst hq
        exact (DirectSum.of_eq_same (β := VXt) (δ a) ((bXt a) (δ a))).symm
      · rw [DirectSum.of_eq_of_ne (β := VXt) (δ a) q ((bXt a) (δ a)) hq, hbasis a]
        exact finiteSliceKirwanClasses_component X I r hr codimension g h bX bZ ux uz a q hq
    have hδ_mod : ∀ a : K, (δ a : ZMod 2) = p a := by
      intro a
      cases a with
      | inl i => rfl
      | inr i =>
          simp only [δ, p, Sum.elim_inr, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
          have h2 : (2 : ZMod 2) = 0 := rfl
          rw [h2]
          ring
    have hint_odd_zmod : ∀ x : ℤ, Odd x ↔ (x : ZMod 2) = 1 := by
      intro x
      rw [Int.odd_iff]
      have h2 : (2 : ZMod 2) = 0 := rfl
      have hdiv : (x : ZMod 2) = ((x % 2 : ℤ) : ZMod 2) := by
        have hq : x = 2 * (x / 2) + x % 2 := by omega
        conv_lhs => rw [hq]
        push_cast
        rw [h2, zero_mul, zero_add]
      rw [hdiv]
      rcases Int.emod_two_eq_zero_or_one x with h0 | h1
      · rw [h0]; simp
      · rw [h1]; simp
    have hdeg_mod : ∀ a : K, (deg a : ZMod 2) = p a := by
      intro a
      cases a with
      | inl i => simp [deg, p]
      | inr i => simp [deg, p]
    have hdeg_par : ∀ a : K, Odd (deg a) ↔ p a = 1 := by
      intro a
      rw [hint_odd_zmod, hdeg_mod]
    have hex00 : (fun d => ((ex.2.1 d).1, s * (ex.2.1 d).2 2)) 0 = 0 := by
      show ((ex.2.1 0).1, s * (ex.2.1 0).2 2) = 0
      have h0 := masterFourierNovikovExponents_blowup_apply X I r hr codimension g
        (0 : effectiveNumericalCurveClasses Xt.structureMap)
      have hz : (0 : effectiveNumericalCurveClasses Xt.structureMap).val = 0 := rfl
      rw [hz] at h0
      rw [h0]
      simp
      exact ⟨map_zero _, Or.inr (map_zero _)⟩
    have hhypo := descendant_unit_column_hypotheses Xt bXt deg p hdeg_par
      (fun d => ((ex.2.1 d).1, s * (ex.2.1 d).2 2)) hex00 (fun _ => 1) rfl DX e u hu0
      δ hbXth hδ_mod desc hdesc
    obtain ⟨hB0, hBu, hW0, hW1⟩ := hhypo
    have hEX := BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite X.structureMap ampleX
    have hp : ∀ d : DX, d ≠ 0 → 0 < e d := fun d hd => hEX.1 d hd
    have hU := unit_expansion_of_origin p e hp desc (fun j => bXt.repr 1 j) u
      (fun i j => by
        have h := hB0 i j
        by_cases hij : i = j
        · rw [ite_eq_left hij] at h ⊢
          exact h
        · rw [ite_eq_right hij] at h ⊢
          exact h)
      hBu
      (fun i d m k => by
        have h := hW0 i d m k
        by_cases hcase : d = 0 ∧ m = 0 ∧ k = 0
        · rw [ite_eq_left hcase] at h ⊢
          exact h
        · rw [ite_eq_right hcase] at h ⊢
          exact h)
      hW1
    obtain ⟨hUnitB, hU0, hU1⟩ := hU
    refine ⟨hUnitB, ?_, ?_⟩
    · intro i d m k
      have hcv := constVector_mulVec_coeff p e (fun j => bXt.repr 1 j) U i d m k 0
      have htrans := hcv.symm.trans (hU0 i d m k)
      by_cases hcase : d = 0 ∧ m = 0 ∧ k = 0
      · rw [ite_eq_left hcase] at htrans ⊢
        exact htrans
      · rw [ite_eq_right hcase] at htrans ⊢
        exact htrans
    · intro i d m k
      have hcv := constVector_mulVec_coeff p e (fun j => bXt.repr 1 j) U i d m k 1
      exact hcv.symm.trans (hU1 i d m k)

end HodgeAtoms
