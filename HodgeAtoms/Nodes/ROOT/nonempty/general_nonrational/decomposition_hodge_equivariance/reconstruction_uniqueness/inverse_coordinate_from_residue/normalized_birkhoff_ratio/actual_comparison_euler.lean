module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation
public import HodgeAtoms.Nodes.«def».iritani.coordinate_inverse
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_connection_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_slice_bulk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_slice_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.euler_substitution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.descendant_first_substitution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.loop_constant_matrix
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.coordinate_parity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.reference_novikov_commutation.blowup_exponent_effective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.descendant_ratio_unit_expansion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.descendant_ratio_unit_expansion.existence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.birkhoff_equivariance.inverse_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_substitution_ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite
import HodgeAtoms.Nodes.«def».iritani.admissible_coordinate_inverse.api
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

/-- The Fourier comparison of the reconstruction input, read in the coordinates of the base and the
center branches, intertwines the Euler direction of the quantum connection of the blowup with that of
the base and the center branches. -/
theorem iritaniActualComparison_euler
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
    let cupBase : Matrix K K ℂ := fun
      | .inl a, .inl b => (bX a.1).repr
          (((DirectSum.of _ 2 ξ * DirectSum.of _ b.1 (bX b.1 b.2) :
            OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)) a.1) a.2
      | .inr a, .inr b => if a.2.1 = b.2.1 then (bZ a.1).repr
          (((ordinaryCohomologyPullback ℂ (Point.continuousMap
              (Over.homMk I.subschemeι rfl : Z[X.over,I] ⟶ X.over)) (DirectSum.of _ 2 ξ) *
            DirectSum.of _ b.1 (bZ b.1 b.2.2) :
            OrdinaryCohomologyRing (ComplexPoint Z[X.over,I]) ℂ)) a.1) a.2.2 else 0
      | _, _ => 0
    let cupBlowup : Matrix K K ℂ := Matrix.of fun i j =>
      bXt.repr (ordinaryCohomologyPullback ℂ (Point.continuousMap
        (Over.homMk I.blowUpπ rfl : Xt.over ⟶ X.over)) (DirectSum.of _ 2 ξ) * bXt j) i
    let actual := IritaniReconstructionInputSeries X I r hr codimension g ampleX ampleW h bX bZ hUnitX hUnitZ frame P one hOne hP bXt
    (∀ i, bXt i = finiteSliceKirwanClasses X I r hr codimension g h bX bZ ux uz i) →
    ∀ (coords : K → S₀) (Ψ M : Matrix K K R), actual coords Ψ M →
    let f (i : K) : S₀ := coords i - scalar (((coords i).coeff 0).coeff 0)
    let resBase (Cs : Matrix K K R) := loopConst Cs ∧
      ∀ i j d m k, coef (Cs i j) d m k 0 = euler d m * coef (M i j) d m k (-1)
    ∀ (hInv : ∃! F : K → S₀, IsAdmissibleCoordinateInverse p e f F),
    let F : K → S₀ := iritaniCoordinateInverse p e f hInv
    ∀ ΨF : Matrix K K R, (∀ i j : K, IsLoopBulkSubstitution p e F (Ψ i j) (ΨF i j)) →
    ∀ desc : Matrix K K Rpow, blowSol F desc →
    let resBlowup (C : Matrix K K R) := loopConst C ∧
      ∀ i j d m k, coef (C i j) d m k 0 = euler d m * coefPow (desc i j) d m k 1
    ∀ Cs, resBase Cs → ∀ C, resBlowup C →
    ∀ (i j : K) (d : DX) (m : K →₀ ℕ) (k z : ℤ),
      euler d m * coef (ΨF i j) d m k z =
        coef ((ΨF * (constMatrix cupBlowup + C) - (constMatrix cupBase + Cs) * ΨF) i j)
          d m k (z + 1) := by
  intro K DX e p S₀ R ux uz origin scalar coef Xt deg stride s ex Rpow originPow coefPow blowSol
    chow rationalize cl mk ξ hξ euler loopConst constMatrix cupBase
    cupBlowup actual hbasis coords Ψ M hactual f resBase hInv F ΨF hΨF desc hdesc resBlowup
    Cs hCs C hC
  have hF := iritaniCoordinateInverse_spec p e f hInv
  have hF0 : ∀ i, ((F i).coeff 0).coeff 0 = 0 := fun i =>
    ((isAdmissibleCoordinateInverse_iff p e f F).mp hF i).1
  have hpe := BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite X.structureMap ampleX
  have hf0 : ∀ i, ((f i).coeff 0).coeff 0 = 0 := by
    intro i
    show ((coords i - scalar (((coords i).coeff 0).coeff 0)).coeff 0).coeff 0 = 0
    rw [TauCeti.NovikovSeries.coeff_sub, TauCeti.SuperMvPowerSeries.coeff_sub,
      TauCeti.NovikovSeries.coeff_single_same, TauCeti.SuperMvPowerSeries.coeff_zero_C, sub_self]
  have hfp := reconstructionCoordinate_parity X I r hr codimension g ampleX ampleW h
    bX bZ hUnitX hUnitZ frame P one hOne hP bXt hbasis coords Ψ M hactual
  have hFp := inverseAction_H_of_admissible p e hpe.1 hpe.2 f F hF hf0 hfp
  let gen (i : K) : S₀ := TauCeti.NovikovSeries.single 0
    (TauCeti.SuperMvPowerSeries.X p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) i)
  have hg0 : ∀ i, ((gen i).coeff 0).coeff 0 = 0 := by
    intro i
    rw [TauCeti.NovikovSeries.coeff_single_same]
    exact (TauCeti.SuperMvPowerSeries.coeff_X i 0).trans
      (ite_eq_right (fun h0 => one_ne_zero (Finsupp.single_eq_zero.mp h0.symm)))
  have hgp : ∀ i d m, ((gen i).coeff d).coeff m ≠ 0 →
      (TauCeti.oddDegree p m : ZMod 2) = p i := by
    intro i d m hne
    by_cases hd : d = 0
    · subst hd
      rw [TauCeti.NovikovSeries.coeff_single_same, TauCeti.SuperMvPowerSeries.coeff_X] at hne
      by_cases hm : m = Finsupp.single i 1
      · rw [hm, TauCeti.oddDegree_single]
        have hz2 : ∀ x : ZMod 2, (((if x = 1 then 1 else 0 : ℕ)) : ZMod 2) = x := by decide
        exact hz2 (p i)
      · exact absurd (ite_eq_right hm) hne
    · refine absurd ?_ hne
      rw [TauCeti.NovikovSeries.coeff_single_of_ne hd]
      rfl
  obtain ⟨desc₀, hdesc₀⟩ := (descendantRatioUnitExpansion X I r hr codimension g ampleX ampleW h
    bX bZ hUnitX hUnitZ frame P one hOne hP bXt hbasis gen hg0).1 hgp
  have hdegp : ∀ i, (deg i : ZMod 2) = p i := by
    rintro (i | i) <;> exact Int.cast_natCast _
  let δ : K → ℕ := Sum.elim (fun i => i.1) (fun i => 2 * i.2.1.val + i.1 + 2)
  have hδp : ∀ i, (δ i : ZMod 2) = p i := by
    rintro (i | i)
    · rfl
    · show ((2 * i.2.1.val + i.1 + 2 : ℕ) : ZMod 2) = (i.1 : ZMod 2)
      have h2 : (2 : ZMod 2) = 0 := by decide
      push_cast
      rw [h2, zero_mul, zero_add, add_zero]
  have hδ : ∀ i, ∃ x, bXt i = DirectSum.of _ (δ i) x := by
    intro i
    refine ⟨(bXt i) _, DFinsupp.ext fun q => ?_⟩
    by_cases hq : q = δ i
    · subst hq
      rw [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ hq, hbasis i]
      exact finiteSliceKirwanClasses_component X I r hr codimension g h bX bZ ux uz i q hq
  obtain ⟨B, hB⟩ := exists_loopConstant_matrix p e desc₀
    (fun i j d m => PowerSeries.coeff 1 (((desc₀ i j).coeff d).coeff m))
    (fun i j d m h0 => by rw [h0, map_zero])
  obtain ⟨C₁, hC₁⟩ := exists_loopConstant_matrix p e desc
    (fun i j d m => PowerSeries.coeff 1 (((desc i j).coeff d).coeff m))
    (fun i j d m h0 => by rw [h0, map_zero])
  obtain ⟨T₁, hT₁⟩ : ∃ T₁ : Matrix K K R, ∀ i j d m (k z : ℤ), coef (T₁ i j) d m k z =
      if z = 0 then coef (M i j) d m k (-1) else 0 := by
    let low : LaurentPolynomial ℂ →+ ℂ := { toFun := fun q => q.coeff (-1), map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hlow0 : (0 : LaurentSeries (LaurentPolynomial ℂ)).map low = 0 :=
      HahnSeries.ext (funext fun _ => map_zero low)
    obtain ⟨T₁, hT₁⟩ := exists_loopConstant_matrix p e M
      (fun i j d m => (((M i j).coeff d).coeff m).map low)
      (fun i j d m h0 => by
        show (((M i j).coeff d).coeff m).map low = 0
        rw [h0]
        exact hlow0)
    exact ⟨T₁, fun i j d m k z => hT₁ i j d m k z⟩
  obtain ⟨σ, hσ⟩ := loopBulkSubstitution_ringHom p e hpe.1 hpe.2 f hf0 hfp
  let T : Matrix K K R := T₁.map σ
  have hBC := descendantFirstCoefficient_substitution Xt bXt δ hδ deg p hdegp hδp DX e
    hpe.1 hpe.2 (fun d => ((ex.2.1 d).1, s * (ex.2.1 d).2 2))
    (fun β => masterFourierNovikovExponents_blowup_fst_mem_effective X I r hr codimension g β)
    (fun _ => 1) F hF0 hFp desc₀ desc hdesc₀ hdesc B C₁ hB hC₁
  have hBl : loopConst B := fun i j d m k z hz => (hB i j d m k z).trans (ite_eq_right hz)
  have hTl : loopConst T₁ := fun i j d m k z hz => (hT₁ i j d m k z).trans (ite_eq_right hz)
  have hB1 : ∀ i j d m k, coef (B i j) d m k 0 = coefPow (desc₀ i j) d m k 1 :=
    fun i j d m k => (hB i j d m k 0).trans (ite_eq_left rfl)
  have hT1 : ∀ i j d m k, coef (T₁ i j) d m k 0 = coef (M i j) d m k (-1) :=
    fun i j d m k => (hT₁ i j d m k 0).trans (ite_eq_left rfl)
  have hdiv := iritaniActualComparison_sliceDivisor X I r hr codimension g ampleX ampleW h
    bX bZ hUnitX hUnitZ frame P one hOne hP bXt ξ hξ hbasis coords Ψ M hactual desc₀ hdesc₀
    B hBl hB1 T₁ hTl hT1 T (fun i j => hσ _)
  have hbulk := iritaniActualComparison_sliceBulk X I r hr codimension g ampleX ampleW h
    bX bZ hUnitX hUnitZ frame P one hOne hP bXt hbasis coords Ψ M hactual desc₀ hdesc₀
    B hBl hB1 T₁ hTl hT1 T (fun i j => hσ _)
  refine eulerEquation_substitution p e hpe.1 hpe.2 f F hF hf0 hfp hFp Ψ ΨF B C₁ T T₁
    cupBlowup cupBase hΨF hBC (fun i j => hσ _) hdiv hbulk C Cs ?_ ?_
  · intro i j d m k z
    by_cases hz : z = 0
    · subst hz
      exact (hC.2 i j d m k).trans (congrArg _ ((hC₁ i j d m k 0).trans (ite_eq_left rfl)).symm)
    · exact (hC.1 i j d m k z hz).trans
        ((mul_eq_zero_of_right _ ((hC₁ i j d m k z).trans (ite_eq_right hz))).symm)
  · intro i j d m k z
    by_cases hz : z = 0
    · subst hz
      exact (hCs.2 i j d m k).trans (congrArg _ (hT1 i j d m k).symm)
    · exact (hCs.1 i j d m k z hz).trans (mul_eq_zero_of_right _ (hTl i j d m k z hz)).symm

end HodgeAtoms
