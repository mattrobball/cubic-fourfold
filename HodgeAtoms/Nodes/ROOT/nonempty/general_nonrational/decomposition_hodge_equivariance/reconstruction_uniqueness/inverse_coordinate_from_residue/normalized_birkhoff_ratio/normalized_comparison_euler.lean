module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation
public import HodgeAtoms.Nodes.«def».iritani.coordinate_inverse
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_connection_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.actual_base_euler
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.actual_comparison_euler
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.euler_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.euler_origin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.loop_constant_matrix
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.normalized_factorization.actual_descendant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite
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

/-- The normalized comparison satisfies the Euler equation of the quantum connection of the blowup,
with the quantum terms of the descendant matrix of the blowup. -/
theorem iritaniNormalizedComparison_euler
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
    ∀ ΨF : Matrix K K R, (∀ i j : K, IsLoopBulkSubstitution p e F (Ψ i j) (ΨF i j)) →
    ∀ desc : Matrix K K Rpow, blowSol F desc →
    let resBlowup (C : Matrix K K R) := loopConst C ∧
      ∀ i j d m k, coef (C i j) d m k 0 = euler d m * coefPow (desc i j) d m k 1
    let A : Matrix K K R := Ring.inverse (Ψ.map origin) * M * ΨF
    IsUnit (Ψ.map origin) → ΨF.map origin = Ψ.map origin →
    ∀ C, resBlowup C → ∀ (i j : K) (d : DX) (m : K →₀ ℕ) (k z : ℤ),
      euler d m * coef (A i j) d m k z =
        coef ((A * (constMatrix cupBlowup + C) - constMatrix cupBlowup * A) i j) d m k (z + 1) := by
  intro K DX e p S₀ R ux uz origin scalar coef Xt deg stride s ex Rpow originPow coefPow blowSol
    chow rationalize cl mk ξ hξ euler loopConst constMatrix cupBlowup actual hbasis coords Ψ M hactual
    f hInv F ΨF hsub desc hdesc resBlowup A hinit hΨ0 C hC
  have he := BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite X.structureMap ampleX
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
  let low : LaurentPolynomial ℂ →+ ℂ :=
    { toFun := fun q => q.coeff (-1), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hlow0 : (0 : LaurentSeries (LaurentPolynomial ℂ)).map low = 0 :=
    HahnSeries.ext (funext fun _ => map_zero low)
  obtain ⟨Cs, hCs⟩ := exists_loopConstant_matrix p e M
    (fun i j d m => HahnSeries.C (euler d m) * (((M i j).coeff d).coeff m).map low)
    (fun i j d m hz => by
      show _ * (((M i j).coeff d).coeff m).map low = 0
      rw [hz]
      exact (congrArg (fun x => HahnSeries.C (euler d m) * x) hlow0).trans (mul_zero _))
  have hCsc : loopConst Cs :=
    fun i j d m k z hz => (hCs i j d m k z).trans (ite_eq_right hz)
  have hCsr : ∀ (i j : K) (d : DX) (m : K →₀ ℕ) (k : ℤ),
      coef (Cs i j) d m k 0 = euler d m * coef (M i j) d m k (-1) := fun i j d m k =>
    (hCs i j d m k 0).trans ((ite_eq_left rfl).trans (by rw [HahnSeries.C_mul_eq_smul]; rfl))
  have h00 : euler 0 0 = 0 := by simp [euler]
  have hzero (E : Matrix K K R) (h1 : loopConst E)
      (h2 : ∀ i j k, coef (E i j) 0 0 k 0 = 0) : ∀ i j, ((E i j).coeff 0).coeff 0 = 0 := by
    intro i j
    refine HahnSeries.ext (funext fun k => LaurentPolynomial.ext fun z => ?_)
    by_cases hz : z = 0
    · subst z
      exact (h2 i j k).trans rfl
    · exact (h1 i j 0 0 k z hz).trans rfl
  have hC0 := hzero C hC.1 fun i j k => (hC.2 i j 0 0 k).trans (by rw [h00, zero_mul])
  have hCs0 := hzero Cs hCsc fun i j k => (hCsr i j 0 0 k).trans (by rw [h00, zero_mul])
  have hME := iritaniActualDescendant_euler X I r hr codimension g ampleX ampleW h
    bX bZ hUnitX hUnitZ frame P one hOne hP bXt ξ hξ hbasis coords Ψ M hactual Cs ⟨hCsc, hCsr⟩
  have hTE := iritaniActualComparison_euler X I r hr codimension g ampleX ampleW h
    bX bZ hUnitX hUnitZ frame P one hOne hP bXt ξ hξ hbasis coords Ψ M hactual
    hInv ΨF hsub desc hdesc Cs ⟨hCsc, hCsr⟩ C hC
  have hcomm := eulerEquation_origin_commute p e he.1
    (Matrix.of fun i j => HahnSeries.C (LaurentPolynomial.C (cupBase i j)))
    (Matrix.of fun i j => HahnSeries.C (LaurentPolynomial.C (cupBlowup i j)))
    ΨF Cs C hCs0 hC0 (fun i j k z => by
      have hh : euler 0 0 * coef (ΨF i j) 0 0 k (z - 1) = _ := hTE i j 0 0 k (z - 1)
      rw [h00, zero_mul, sub_add_cancel] at hh
      exact hh.symm)
  have hcomm' : constMatrix cupBase * Ψ.map origin = Ψ.map origin * constMatrix cupBlowup := by
    rw [← hΨ0]
    exact hcomm
  have hdec : (fun a b : K => LinearOrder.toDecidableEq a b) =
      (inferInstanceAs (DecidableEq (Idx(ιX,ιZ,r)))) := Subsingleton.elim _ _
  have key := eulerEquation_normalized_product p e (Ψ.map origin) M ΨF (constMatrix cupBase)
    (constMatrix cupBlowup) Cs C
  rw [hdec] at key
  refine key hinit ?_ hcomm' hME hTE
  intro i j d m k z hdm
  show ((((origin (Ψ i j)).coeff d).coeff m).coeff k).coeff z = 0
  by_cases hd : d = 0
  · subst d
    have hm : m ≠ 0 := hdm.resolve_left (not_not.mpr rfl)
    have hx : ((origin (Ψ i j)).coeff 0).coeff m = 0 := by
      show ((TauCeti.NovikovSeries.single 0 (TauCeti.SuperMvPowerSeries.C p _
        (((Ψ i j).coeff 0).coeff 0)) : R).coeff 0).coeff m = 0
      rw [TauCeti.NovikovSeries.coeff_single_same, TauCeti.SuperMvPowerSeries.coeff_C]
      exact ite_eq_right hm
    rw [hx]
    rfl
  · have hx : (origin (Ψ i j)).coeff d = 0 := TauCeti.NovikovSeries.coeff_single_of_ne hd _
    rw [hx]
    rfl

end HodgeAtoms
