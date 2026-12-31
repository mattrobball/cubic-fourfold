module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation
public import HodgeAtoms.Nodes.«def».iritani.coordinate_inverse
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_connection_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.betti_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.birkhoff_equivariance.translated_parity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.birkhoff_equivariance.inverse_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.birkhoff_equivariance.loop_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.birkhoff_equivariance.birkhoff_subst_inv_of_pos
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.birkhoff_equivariance.birkhoff_psi_subst
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.birkhoff_equivariance.basis_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite

public noncomputable section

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

open HodgeAtoms.TwistInvariance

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

/-- The unit residue, its admissible inverse, the translated base and center coordinates and the reconstructed regular comparison intertwine the actual block and blowup Hodge actions. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.birkhoff_equivariance.coordinate_inverse_equivariance"]
theorem birkhoffCoordinateInverseEquivariance
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (n r : ℕ) [SmoothOfRelativeDimension n X.over.hom]
    [SmoothOfRelativeDimension (n-r) (I.subschemeι ≫ X.over.hom)]
    (hr : 2 ≤ r) (hrn : r ≤ n)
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
    let actual := IritaniReconstructionInputSeries X I r hr codimension g ampleX ampleW h bX bZ hUnitX hUnitZ frame P one hOne hP bXt
    let cn := masterCenterNormalData X I r hr codimension
    let YB := Over.mk (I.blowUpπ ≫ X.over.hom)
    letI : IsProjective X.over.hom := X.projective
    letI : SmoothOfRelativeDimension n YB.hom :=
      smoothOfRelativeDimension_blowUpπ_comp X.over.hom n r I hrn
    letI : Smooth YB.hom := SmoothOfRelativeDimension.smooth (n := n) (f := YB.hom)
    letI : IsProjective YB.hom :=
      cn.2.2.2.2.2.2.2.2.2.2.2.1
    let HB := smoothProjectiveBettiHodgeStructure YB
    let VB := ⨁ d : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint YB)) d : Type)
    letI : FiniteDimensional ℚ VB := (componentwiseBettiHodgeFacts YB).1
    let fixed := Offline.hodgeGroupComplexFixedSubspace VB HB
    let dec := blowupDecompositionMap X.over.hom n r I hr hrn
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let decX := dec ∘ₗ LinearMap.inl ℚ _ _
    let embedX (v : HX) :=
      decX.baseChange ℂ ((eulerBettiComparison X).symm
        ((complexBettiToTauCeti (TopCat.of (ComplexPoint X.over))).symm v))
    let YZ := Over.mk (I.subschemeι ≫ X.over.hom)
    let TC := TopCat.of (ComplexPoint cn.1.over)
    let TZ := TopCat.of (ComplexPoint YZ)
    let VC := ⨁ d : ℕ, (Cohomology ℚ TC d : Type)
    let VZ := ⨁ d : ℕ, (Cohomology ℚ TZ d : Type)
    let isoZ : TZ ⟶ TC := TopCat.ofHom (Point.continuousMap cn.2.1.inv)
    let pullZ : VC →ₗ[ℚ] VZ := DirectSum.lmap fun d => cohomologyMap ℚ d isoZ
    let decZ (l : Fin (r - 1)) :=
      dec ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.single ℚ _ l ∘ₗ pullZ
    let HC := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
    let embedZ (l : Fin (r - 1)) (v : HC) :=
      (decZ l).baseChange ℂ ((eulerBettiComparison cn.1).symm ((complexBettiToTauCeti TC).symm v))
    let basisClass : K → ℂ ⊗[ℚ] VB := Sum.elim
      (fun i => embedX (DirectSum.of _ i.1 (bX i.1 i.2)))
      (fun i => embedZ i.2.1 (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
        (DirectSum.of _ i.1 (bZ i.1 i.2.2))))
    let action := hodgeGroupComplexPointActionHom VB HB
    let gen (i : K) : S₀ := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.X p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) i)
    let lin (U : Matrix K K ℂ) (v : K → S₀) (i : K) :=
      ∑ j, scalar (HahnSeries.C (U i j)) * v j
    let overRing (U : Matrix K K ℂ) : Matrix K K R := U.map (fun a =>
      TauCeti.NovikovSeries.single 0 (TauCeti.SuperMvPowerSeries.C p _
        (HahnSeries.C (LaurentPolynomial.C a))))
    let subst (v : K → S₀) (A B : Matrix K K R) :=
      ∀ i j, IsLoopBulkSubstitution p e v (A i j) (B i j)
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
    ∀ pt, ∃ U : Matrix K K ℂ,
      (∀ i, action pt (basisClass i) = ∑ j : K, U j i • basisClass j) ∧
      IsUnit U ∧
      let T := overRing U
      let Ti := overRing (Ring.inverse U)
      let gv := lin U gen
      T.mulVec unit = unit → T * init = init * T →
      lin U (fun i => scalar (((coords i).coeff 0).coeff 0)) =
        (fun i => scalar (((coords i).coeff 0).coeff 0)) →
      subst gv N (T * N * Ti) → subst gv Ppos (T * Ppos * Ti) →
      (∀ i, NovikovSuperSubstitution p e gv (F i) (lin U F i)) ∧
      (∀ i, NovikovSuperSubstitution p e gv (f i) (lin U f i)) ∧
      (∀ i, NovikovSuperSubstitution p e gv (coords i) (lin U coords i)) ∧
      (∀ i d m k, coef (N.mulVec unit i) d m k (-1) =
        (-1) ^ (TauCeti.oddDegree p m * (p i).val) * (((F i).coeff d).coeff m).coeff k) ∧
      (∀ i j, IsLoopBulkSubstitution p e f (ΨF i j) (Ψ i j)) ∧
      subst gv Ψ (T * Ψ * Ti) := by
  intro K IX IZ DX e p S₀ R ux uz origin scalar coef neg pos norm unit Xt deg stride s ex
    blowSol actual cn YB HB VB fixed dec HX decX embedX YZ TC TZ VC VZ isoZ pullZ decZ HC embedZ
    basisClass action gen lin overRing subst hBasis
  have hrec := iritaniReconstructionUniqueness X I r hr codimension g ampleX ampleW h bX bZ hUnitX
    hUnitZ frame P one hOne hP bXt hBasis
  obtain ⟨hrec1, hrec2⟩ := hrec
  refine ⟨hrec1, fun coords Ψ M hactual => ?_⟩
  intro f init G
  obtain ⟨-, hInv, ΨF, hsubF, hcls⟩ := hrec2 coords Ψ M hactual
  obtain ⟨-, -, -, -, -, -, hIsUnitInit, hIsUnitM, hnegM, hM1, hIsUnitΨF, hposΨF, hposPpos,
    hΨF1, hPpos1, hIsUnitN, hnegN, hnegNinv, hnormN, hN1, hG, -, hdesc⟩ := hcls
  obtain ⟨-, -, -, -, hres, hsplit, hreverse, -⟩ := hdesc
  refine ⟨hInv, ?_⟩
  intro F
  refine ⟨ΨF, hsubF, ?_⟩
  intro N Ppos
  refine ⟨hIsUnitInit, hIsUnitM, hnegM, hM1, hIsUnitΨF, hposΨF, hposPpos, hΨF1, hPpos1,
    hIsUnitN, hnegN, hnegNinv, hnormN, hN1, hG, ?_⟩
  intro pt
  obtain ⟨-, -, hpt⟩ := birkhoffBasis X I n r hr hrn codimension bX bZ
  obtain ⟨U, ha, hu, hpar⟩ := hpt pt
  refine ⟨U, ha, hu, ?_⟩
  intro T Ti gv hunit _hcomm hconst hNsub hPsub
  obtain ⟨hpA, heA⟩ := HodgeAtoms.BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite
    X.structureMap ampleX
  have hp : ∀ d, d ≠ 0 → 0 < e d := fun d hd => hpA d hd
  have he : ∀ C : ℝ, {d | e d < C}.Finite := fun C => heA C
  have hparity := translatedSliceCoordinates_centered_parity X I n r hr hrn codimension g ampleX
    ampleW h bX bZ hUnitX hUnitZ frame P one hOne hP bXt hBasis coords Ψ M hactual
  have hfZ : ∀ i, ((f i).coeff 0).coeff 0 = 0 := fun i => hparity.1 i
  have hfH : ∀ i d m, ((f i).coeff d).coeff m ≠ 0 →
      (TauCeti.oddDegree p m : ZMod 2) = p i := fun i d m => hparity.2 i d m
  have hFAdm : IsAdmissibleCoordinateInverse p e f F := iritaniCoordinateInverse_spec p e f hInv
  have hFpar := inverseAction_H_of_admissible p e hp he f F hFAdm hfZ hfH
  obtain ⟨σ, τ, hσOp, hτOp, hσscalar, hτscalar, hcommute⟩ :=
    inverseAction p e hp he f F U hfZ hfH hFAdm hpar
  let v : K → S₀ := fun j => loopConstS p e (bXt.repr 1 j)
  have hLS : ∀ x : ℂ, loopConstS p e x = scalar (HahnSeries.C x) :=
    fun x => loopConstS_apply p e x
  have hvS : ∀ j, σ (v j) = v j := by
    intro j
    show σ (loopConstS p e (bXt.repr 1 j)) = loopConstS p e (bXt.repr 1 j)
    rw [hLS]
    exact hσscalar (HahnSeries.C (bXt.repr 1 j))
  have hvT : ∀ x, τ (loopConstS p e x) = loopConstS p e x := by
    intro x
    rw [hLS]
    exact hτscalar (HahnSeries.C x)
  have hTj : T = U.map (loopConstR p e) := by
    funext i j
    rw [show T i j = (U.map (fun a => TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p _ (HahnSeries.C (LaurentPolynomial.C a))))) i j from rfl,
      Matrix.map_apply (M := U) (f := fun a => TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p _ (HahnSeries.C (LaurentPolynomial.C a)))),
      Matrix.map_apply (M := U) (f := loopConstR p e)]
    exact (loopConstR_apply p e (U i j)).symm
  have hTi' : Ti = (Ring.inverse U).map (loopConstR p e) := by
    funext i j
    rw [show Ti i j = ((Ring.inverse U).map (fun a => TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p _ (HahnSeries.C (LaurentPolynomial.C a))))) i j from rfl,
      Matrix.map_apply (M := Ring.inverse U) (f := fun a => TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p _ (HahnSeries.C (LaurentPolynomial.C a)))),
      Matrix.map_apply (M := Ring.inverse U) (f := loopConstR p e)]
    exact (loopConstR_apply p e (Ring.inverse U i j)).symm
  have hunitEq : ∀ i, unit i = loopConstR p e (bXt.repr 1 i) :=
    fun i => (loopConstR_apply p e (bXt.repr 1 i)).symm
  have hlin_def : ∀ (u : K → S₀) (i : K),
      lin U u i = ∑ j, loopConstS p e (U i j) * u j := by
    intro u i
    show (∑ j, scalar (HahnSeries.C (U i j)) * u j) =
      ∑ j, loopConstS p e (U i j) * u j
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hLS]
  have hTmap : T.map (loopCoeffHom p e (0 : ℤ)) = U.map (loopConstS p e) := by
    rw [hTj, Matrix.map_map]
    congr 1
    funext a
    show loopCoeffHom p e (0 : ℤ) (loopConstR p e a) = loopConstS p e a
    rw [loopCoeffHom_const, if_pos rfl]
  have hunit_map : ∀ i, loopCoeffHom p e (0 : ℤ) ((T.mulVec unit) i) =
      (U.map (loopConstS p e)).mulVec v i := by
    intro i
    have h1 := congrFun (loopCoeffHom_mulVec p e (0 : ℤ) T (bXt.repr 1)) i
    rw [hTmap,
      show (fun j => loopConstS p e (bXt.repr 1 j)) = v from rfl,
      show (fun j => loopConstR p e (bXt.repr 1 j)) = fun j => unit j from
        funext fun j => (hunitEq j).symm] at h1
    exact h1
  have hvFix : (U.map (loopConstS p e)).mulVec v = v := by
    funext i
    rw [← hunit_map i, hunit, hunitEq i, loopCoeffHom_const, if_pos rfl]

  have hDzDiz : (Ring.inverse U).map (loopConstS p e) * U.map (loopConstS p e) = 1 := by
    have h1 : (loopConstS p e).mapMatrix (Ring.inverse U * U) = 1 := by
      rw [Ring.inverse_mul_cancel U hu, map_one]
    rw [map_mul] at h1
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply]
    exact h1
  have hDizFix : ((Ring.inverse U).map (loopConstS p e)).mulVec v = v := by
    have h2 : ((Ring.inverse U).map (loopConstS p e)).mulVec
        ((U.map (loopConstS p e)).mulVec v) = v := by
      rw [Matrix.mulVec_mulVec, hDzDiz, Matrix.one_mulVec]
    rwa [hvFix] at h2
  have hNsubz : ∀ (z : ℤ) (i j : K),
      σ ((N.map (loopCoeffHom p e z)) i j) =
        (U.map (loopConstS p e) * (N.map (loopCoeffHom p e z)) *
          (Ring.inverse U).map (loopConstS p e)) i j := by
    intro z i j
    have h := (isLoopBulkSubstitution_iff_loopCoeffHom p e gv σ hσOp (N i j)
        ((T * N * Ti) i j)).mp (hNsub i j) z
    rw [Matrix.map_apply, h]
    show loopCoeffHom p e z ((T * N * Ti) i j) = _
    rw [hTj, hTi']
    have e' := Matrix.map_apply (M := U.map (loopConstR p e) * N *
      (Ring.inverse U).map (loopConstR p e)) (f := loopCoeffHom p e z) (i := i) (j := j)
    rw [← e', loopCoeffHom_map_conj]
  have hE : ∀ i, σ ((N.map (loopCoeffHom p e (-1 : ℤ))).mulVec v i) =
      lin U (fun j => (N.map (loopCoeffHom p e (-1 : ℤ))).mulVec v j) i := by
    intro i
    have h1 : σ (∑ j, (N.map (loopCoeffHom p e (-1 : ℤ))) i j * v j) =
        ∑ j, (U.map (loopConstS p e) * (N.map (loopCoeffHom p e (-1 : ℤ))) *
          (Ring.inverse U).map (loopConstS p e)) i j * v j := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, hvS j, hNsubz]
    have h4 : (U.map (loopConstS p e) * (N.map (loopCoeffHom p e (-1 : ℤ))) *
          (Ring.inverse U).map (loopConstS p e)).mulVec v =
        (U.map (loopConstS p e)).mulVec ((N.map (loopCoeffHom p e (-1 : ℤ))).mulVec v) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hDizFix]
    rw [Matrix.mulVec_apply_eq_sum, h1, ← Matrix.mulVec_apply_eq_sum, h4,
      Matrix.mulVec_apply_eq_sum, hlin_def]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.map_apply]
  have hwE : ∀ i, (N.map (loopCoeffHom p e (-1 : ℤ))).mulVec v i =
      loopCoeffHom p e (-1 : ℤ) ((N.mulVec unit) i) := by
    intro i
    have h := congrFun (loopCoeffHom_mulVec p e (-1 : ℤ) N (bXt.repr 1)) i
    rw [show (fun j => loopConstS p e (bXt.repr 1 j)) = v from rfl,
      show (fun j => loopConstR p e (bXt.repr 1 j)) = fun j => unit j from
        funext fun j => (hunitEq j).symm] at h
    exact h.symm
  have hresAt : ∀ i d m k, coef (N.mulVec unit i) d m k (-1) =
      (-1) ^ (TauCeti.oddDegree p m * (p i).val) * (((F i).coeff d).coeff m).coeff k := by
    intro i d m k
    have h1 := hres i d m k (-1) (le_refl _)
    rwa [if_pos rfl] at h1
  have hFres : ∀ i, (N.map (loopCoeffHom p e (-1 : ℤ))).mulVec v i =
      if p i = 0 then F i else -F i := by
    intro i
    apply TauCeti.NovikovSeries.ext
    intro d
    apply TauCeti.SuperMvPowerSeries.ext
    funext m
    apply HahnSeries.ext
    funext k
    have hwc : ((((N.map (loopCoeffHom p e (-1 : ℤ))).mulVec v i).coeff d).coeff m).coeff k =
        (-1 : ℂ) ^ (TauCeti.oddDegree p m * (p i).val) *
          (((F i).coeff d).coeff m).coeff k := by
      rw [hwE i, loopCoeffHom_coeff]
      have h1 := hres i d m k (-1) (le_refl _)
      rwa [if_pos rfl] at h1
    by_cases hpi : p i = 0
    · rw [if_pos hpi, hwc, hpi, show ((0 : ZMod 2)).val = 0 by decide, mul_zero, pow_zero,
        one_mul]
    · have hpi1 : p i = 1 := by
        rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (p i) with h | h
        · exact absurd h hpi
        · exact h
      have hneg : ((((if p i = 0 then F i else -F i)).coeff d).coeff m).coeff k =
          -(((F i).coeff d).coeff m).coeff k := by
        rw [if_neg hpi, TauCeti.NovikovSeries.coeff_neg,
          TauCeti.SuperMvPowerSeries.coeff_neg, HahnSeries.coeff_neg]
      rw [hneg, hwc, hpi1]
      by_cases hX : ((F i).coeff d).coeff m = 0
      · rw [hX]
        simp
      · have hFh := hFpar i d m hX
        have hodd : Odd (TauCeti.oddDegree p m) := by
          rcases Nat.even_or_odd (TauCeti.oddDegree p m) with heven | hodd
          · exfalso
            rcases heven with ⟨q, hq⟩
            have h0 : ((q + q : ℕ) : ZMod 2) = 0 := by
              rw [Nat.cast_add, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
            rw [hq, h0] at hFh
            rw [hpi1] at hFh
            exact absurd hFh (by decide)
          · exact hodd
        rw [show (1 : ZMod 2).val = 1 by decide, mul_one, Odd.neg_one_pow hodd]
        ring

  have hσF : ∀ i, σ (F i) = lin U F i := by
    intro i
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (p i) with hpi | hpi
    · have hterm : ∀ j, loopConstS p e (U i j) * (N.map (loopCoeffHom p e (-1 : ℤ))).mulVec v j =
          loopConstS p e (U i j) * F j := by
        intro j
        by_cases hU : U i j = 0
        · rw [hU, map_zero, zero_mul, zero_mul]
        · have hpj : p j = 0 := by
            rw [← hpi]
            exact (hpar i j hU).symm
          rw [hFres j, if_pos hpj]
      have hlinEq : lin U (fun j => (N.map (loopCoeffHom p e (-1 : ℤ))).mulVec v j) i =
          lin U (fun j => F j) i := by
        rw [hlin_def, hlin_def]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hterm j]
      have hveci : (N.map (loopCoeffHom p e (-1 : ℤ))).mulVec v i = F i := by
        rw [hFres i, if_pos hpi]
      have h1 := hE i
      rw [hveci, hlinEq] at h1
      exact h1
    · have hterm : ∀ j, loopConstS p e (U i j) * (N.map (loopCoeffHom p e (-1 : ℤ))).mulVec v j =
          -(loopConstS p e (U i j) * F j) := by
        intro j
        by_cases hU : U i j = 0
        · rw [hU, map_zero, zero_mul, zero_mul, neg_zero]
        · have hpj : p j = 1 := by
            rw [← hpi]
            exact (hpar i j hU).symm
          rw [hFres j, if_neg (by rw [hpj]; decide)]
          exact mul_neg ((loopConstS p e) (U i j)) (F j)
      have hlinEq : lin U (fun j => (N.map (loopCoeffHom p e (-1 : ℤ))).mulVec v j) i =
          -lin U (fun j => F j) i := by
        rw [hlin_def, hlin_def, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hterm j]
      have hveci : (N.map (loopCoeffHom p e (-1 : ℤ))).mulVec v i = -F i := by
        rw [hFres i, if_neg (by rw [hpi]; decide)]
      have h1 := hE i
      rw [hveci, map_neg, hlinEq] at h1
      exact neg_injective h1
  have hσf : ∀ i, σ (f i) = lin U f i := (hcommute hσF).1
  have hστ : ∀ a, σ (τ a) = τ (σ a) := (hcommute hσF).2
  have hPsub' : subst gv Ppos (U.map (loopConstR p e) * Ppos *
      (Ring.inverse U).map (loopConstR p e)) := by
    rw [← hTj, ← hTi']
    exact hPsub
  have hΨFsub : ∀ i j, IsLoopBulkSubstitution p e gv (ΨF i j) ((T * ΨF * Ti) i j) := by
    intro i j
    rw [hTj, hTi']
    exact birkhoff_subst_inv_of_pos r p e hp he U hu ΨF hIsUnitΨF hposΨF hposPpos gv σ hσOp hPsub' i j
  have hsubstPsi : ∀ i j, IsLoopBulkSubstitution p e gv (Ψ i j) ((T * Ψ * Ti) i j) :=
    birkhoff_psi_subst r p e f U Ψ ΨF T Ti gv σ τ hTj hTi' hσOp hτOp hστ hvT hΨFsub hreverse
  have hlin_add : ∀ (u w : K → S₀) (i : K),
      lin U (fun j => u j + w j) i = lin U u i + lin U w i := by
    intro u w i
    show (∑ j, scalar (HahnSeries.C (U i j)) * (u j + w j)) =
      (∑ j, scalar (HahnSeries.C (U i j)) * u j) +
        ∑ j, scalar (HahnSeries.C (U i j)) * w j
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by rw [mul_add]
  have hlin_scalarVec : ∀ i,
      lin U (fun j => scalar (((coords j).coeff 0).coeff 0)) i =
        scalar (((coords i).coeff 0).coeff 0) := fun i => congrFun hconst i
  have hσcoords : ∀ i, σ (coords i) = scalar (((coords i).coeff 0).coeff 0) + σ (f i) := by
    intro i
    conv_lhs => rw [hsplit i]
    rw [map_add]
    congr 1
    · exact hσscalar _
  have hlin_coords : ∀ i, lin U coords i =
      scalar (((coords i).coeff 0).coeff 0) + lin U f i := by
    intro i
    have h1 : coords = fun j => scalar (((coords j).coeff 0).coeff 0) + f j :=
      funext fun j => hsplit j
    conv_lhs => rw [h1]
    rw [hlin_add, hlin_scalarVec]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [← hσF i]
    exact hσOp (F i)
  · intro i
    rw [← hσf i]
    exact hσOp (f i)
  · intro i
    have h2 : lin U coords i = σ (coords i) := by
      rw [hlin_coords i, hσcoords i, hσf i]
    rw [h2]
    exact hσOp (coords i)
  · intro i d m k
    exact hresAt i d m k
  · exact hreverse
  · intro i j
    exact hsubstPsi i j

end HodgeAtoms
