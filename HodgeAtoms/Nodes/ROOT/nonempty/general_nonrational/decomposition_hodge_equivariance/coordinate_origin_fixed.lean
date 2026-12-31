module

public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.betti_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series.api
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.center_fourier_columns.center_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.birkhoff_equivariance.basis_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.translated_slice_origin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.target_origin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.fixed_ramified_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.split_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.rational_hodge_classes_fixed.fixed_subspace.abstract_complex_fixed_subspace.api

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

/-- The constant coordinates of the reconstructed mirror map are fixed
by the Hodge action in the decomposition basis. -/
theorem birkhoff_coordinate_origin_fixed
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
    let DX := effectiveNumericalCurveClasses X.structureMap
    let e := (ampleCurveEnergy X.structureMap ampleX).comp DX.subtype
    let p : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
    let S₀ := 𝒮(p,e,LaurentSeries ℂ)
    let ux := hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let uz := hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let scalar (a : LaurentSeries ℂ) : S₀ := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p _ a)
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
    let lin (U : Matrix K K ℂ) (v : K → S₀) (i : K) :=
      ∑ j, scalar (HahnSeries.C (U i j)) * v j
    ∀ coords Ψ M, actual coords Ψ M →
    ∀ pt (U : Matrix K K ℂ),
    (∀ i, action pt (basisClass i) = ∑ j : K, U j i • basisClass j) →
    lin U (fun i => scalar (((coords i).coeff 0).coeff 0)) =
      (fun i => scalar (((coords i).coeff 0).coeff 0)) := by
  intro K DX e p S₀ ux uz scalar actual cn YB HB VB fixed dec HX decX embedX
    YZ TC TZ VC VZ isoZ pullZ decZ HC embedZ basisClass action lin coords Ψ M hrec pt U hU
  let : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  let : Smooth X.over.hom := X.smooth
  let : IsProjective X.over.hom := X.projective
  obtain ⟨curve, hcurve, htr, -⟩ := (iritaniReconstructionInputSeries_def X I r hr codimension
    g ampleX ampleW h bX bZ hUnitX hUnitZ frame P one hOne hP bXt coords Ψ M).mp hrec
  have hw := (masterEffectiveEnergy_pos_and_finite X.over I r hr codimension _ g ampleW).1
  have h0 : curve 0 = 0 := Subtype.ext (hcurve 0)
  obtain ⟨b, hb, -⟩ := birkhoffBasis X I n r hr hrn codimension bX bZ
  have hlin : LinearIndependent ℂ basisClass := by
    rw [← show (⇑b) = basisClass from funext hb]
    exact b.linearIndependent
  let maps := finiteSliceNormalizedSeries X I r hr codimension g h bX bZ ux uz N
    frame.basis one frame.degree hOne frame.homogeneous P hP bXt ampleW
  let target : K → _ := Sum.elim maps.2.1 (fun i : Σ d, Fin (r - 1) × ιZ d =>
    maps.2.2 i.2.1 ⟨i.1, i.2.2⟩)
  let y (i : K) := ((target i).coeff 0).coeff 0
  let stride : ℕ := if Even r then 1 else 2
  refine fixed_ramified_coordinates p e basisClass hlin (action pt).toLinearMap U hU
    (fun i => ((coords i).coeff 0).coeff 0) stride y
    (IsTranslatedSliceCoordinateFamily.origin_coeff htr hw h0) ?_
  intro k
  obtain ⟨hx, hz, -⟩ := initialHodgeInvariance X I n r hr hrn codimension g h ampleW bX bZ
    ux uz frame one hOne P hP
  obtain ⟨htx, htz⟩ := finiteSliceNormalizedSeries_target_origin X I r hr codimension g
    ampleW h bX bZ hUnitX hUnitZ frame P one hOne hP bXt
  let d : ℤ := (r - 1 : ℕ)
  let x : HX := if d ∣ k then P.source.primary ((-(k / d)) • qExponent _) 0 else 0
  let hj (j : Fin (r - 1)) : HC := ordinaryCohomologyPullback ℂ
    (Point.continuousMap cn.2.1.hom) (masterCenterBranchShift X I r hr codimension j)
  let shift (j : Fin (r - 1)) : HC := (((r : ℂ) - 1) * lambdaPhase r j.val) • (1 : HC)
  let eta (j : Fin (r - 1)) : HC :=
    (if k = 0 then hj j else 0) + (P.center j).primary (0,k) 0 -
      (if k = -1 then shift j else 0)
  let HZ := OrdinaryCohomologyRing (ComplexPoint YZ) ℂ
  let back : HC →ₗ[ℂ] HZ :=
    (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)).toLinearMap
  let forward : HZ →ₗ[ℂ] HC :=
    (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)).toLinearMap
  have hfb (v : HC) : forward (back v) = v := by
    let i : TC ≅ TZ := TopCat.isoOfHomeo (Point.isoMapHomeomorph cn.2.1)
    have hi := ordinaryCohomologyPullback_comp_stage i.hom i.inv v
    rw [i.hom_inv_id, ordinaryCohomologyPullback_id_apply] at hi
    exact hi.symm
  let f : HX →ₗ[ℂ] (ℂ ⊗[ℚ] VB) := (decX.baseChange ℂ).comp
    (((complexBettiToTauCeti (TopCat.of (ComplexPoint X.over))).symm.trans
      (eulerBettiComparison X).symm).toLinearMap)
  let t (j : Fin (r-1)) : HC →ₗ[ℂ] (ℂ ⊗[ℚ] VB) := ((decZ j).baseChange ℂ).comp
    (((complexBettiToTauCeti TC).symm.trans (eulerBettiComparison cn.1).symm).toLinearMap)
  have hbase (i : Σ q, ιX q) : (y (.inl i)).coeff k = (bX i.1).repr (x i.1) i.2 := by
    refine (htx i k).trans ?_
    change (if d ∣ k then (bX i.1).repr (P.source.primary ((-(k / d)) • qExponent _) 0 i.1) i.2 else 0) = _
    by_cases hd : d ∣ k
    · simp only [x, ite_eq_left hd]
    · simp only [x, ite_eq_right hd, DFinsupp.zero_apply, map_zero, Finsupp.zero_apply]
  have he : ∑ i, (y i).coeff k • basisClass i = f x + ∑ j, t j (forward (back (eta j))) :=
    sum_split_degree_coordinates bX bZ f (fun j => (t j).comp forward)
      x (fun j => back (eta j)) (fun i => (y i).coeff k) hbase (fun j i => htz j i k)
  simp only [hfb] at he
  rw [he]
  let : SmoothOfRelativeDimension n YB.hom :=
    smoothOfRelativeDimension_blowUpπ_comp X.over.hom n r I hrn
  let : Smooth YB.hom := SmoothOfRelativeDimension.smooth (n := n) (f := YB.hom)
  let : IsProjective YB.hom := cn.2.2.2.2.2.2.2.2.2.2.2.1
  let : FiniteDimensional ℚ VB := (componentwiseBettiHodgeFacts YB).1
  refine (Offline.mem_hodgeGroupComplexFixedSubspace_iff VB HB _).mp ?_ pt
  refine fixed.add_mem ?_ (fixed.sum_mem fun j _ => ?_)
  · dsimp only [x]
    split
    · exact hx _
    · rw [map_zero]
      exact fixed.zero_mem
  · exact hz j k j

end HodgeAtoms
