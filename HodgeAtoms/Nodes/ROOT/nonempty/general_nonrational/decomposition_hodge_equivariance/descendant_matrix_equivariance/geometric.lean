module

public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.betti_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti

public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.iritani_blowup_initial_classes_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.birkhoff_equivariance.basis_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.rational_hodge_classes_fixed.fixed_subspace.abstract_complex_fixed_subspace.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.center_mirror_origins_fixed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.blowup_actions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.fixed_block
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.matrix_blocks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.affine_hodge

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

/-- The normalized descendant matrix in a reconstruction input transforms by
conjugation under a block action which fixes the coordinate origin. -/
theorem birkhoff_descendant_equivariance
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
    let R := 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))
    let gen (i : K) : S₀ := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.X p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) i)
    let overRing (U : Matrix K K ℂ) : Matrix K K R := U.map (fun a =>
      TauCeti.NovikovSeries.single 0 (TauCeti.SuperMvPowerSeries.C p _
        (HahnSeries.C (LaurentPolynomial.C a))))
    ∀ coords Ψ M, actual coords Ψ M →
    ∀ pt (UX : Matrix (Σ q, ιX q) (Σ q, ιX q) ℂ) (UZ : Matrix (Σ q, ιZ q) (Σ q, ιZ q) ℂ),
    IsUnit UX → IsUnit UZ →
    (∀ i j, UX i j ≠ 0 → i.1 = j.1) → (∀ i j, UZ i j ≠ 0 → i.1 = j.1) →
    let U : Matrix K K ℂ := Matrix.of fun i j => match i, j with
      | .inl a, .inl b => UX a b
      | .inr ⟨d, l, a⟩, .inr ⟨d', l', b⟩ => if l = l' then UZ ⟨d, a⟩ ⟨d', b⟩ else 0
      | _, _ => 0
    (∀ i, action pt (basisClass i) = ∑ j : K, U j i • basisClass j) →
    IsUnit U → (∀ i j, U i j ≠ 0 → p i = p j) →
    lin U (fun i => scalar (((coords i).coeff 0).coeff 0)) =
      (fun i => scalar (((coords i).coeff 0).coeff 0)) →
    ∀ i j, IsLoopBulkSubstitution p e (lin U gen) (M i j)
      ((overRing U * M * overRing (Ring.inverse U)) i j) := by
  intro K DX e p S₀ ux uz scalar actual cn YB HB VB fixed dec HX decX embedX
    YZ TC TZ VC VZ isoZ pullZ decZ HC embedZ basisClass action lin R gen overRing
    coords Ψ M hrec pt UX UZ hUX hUZ hdX hdZ U hact hunit hpar hconst
  let : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  let : Smooth X.over.hom := X.smooth
  let : IsProjective X.over.hom := X.projective
  let : SmoothOfRelativeDimension n YB.hom :=
    smoothOfRelativeDimension_blowUpπ_comp X.over.hom n r I hrn
  let : Smooth YB.hom := SmoothOfRelativeDimension.smooth (n := n) (f := YB.hom)
  let : IsProjective YB.hom := cn.2.2.2.2.2.2.2.2.2.2.2.1
  let : FiniteDimensional ℚ VB := (componentwiseBettiHodgeFacts YB).1
  obtain ⟨_, _, _, _, base, center, hb, hc, MX, MZ, hMX, hMZ, hnX, hnZ, hM⟩ :=
    (iritaniReconstructionInputSeries_def X I r hr codimension
      g ampleX ampleW h bX bZ hUnitX hUnitZ frame P one hOne hP bXt coords Ψ M).mp hrec
  obtain ⟨hpos, hfin⟩ := BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite X.structureMap ampleX
  obtain ⟨b, hbas, -⟩ := birkhoffBasis X I n r hr hrn codimension bX bZ
  have hlin : LinearIndependent ℂ basisClass := by
    rw [← show (⇑b) = basisClass from funext hbas]
    exact b.linearIndependent
  obtain ⟨ptX, ptZ, hx, hz⟩ := blowup_descendant_actions X I n r hr hrn codimension pt
  let deg : K → ℤ := Sum.elim (fun i => i.1) (fun i => i.1)
  have hp (i : K) : Odd (deg i) ↔ p i = 1 := by
    cases i <;> simp only [deg, p, Sum.elim_inl, Sum.elim_inr, Int.odd_natCast,
      ZMod.natCast_eq_one_iff_odd]
  let c₀ (i : K) := ((coords i).coeff 0).coeff 0
  let origin (a : R) : R := TauCeti.NovikovSeries.single 0
    (TauCeti.SuperMvPowerSeries.C p _ ((a.coeff 0).coeff 0))
  let nx := Ring.inverse (MX.map origin) * MX
  let nz (j : Fin (r-1)) := Ring.inverse ((MZ j).map origin) * MZ j
  have hdec : (instDecidableEqSum : DecidableEq (Idx(ιX,ιZ,r))) =
      LinearOrder.toDecidableEq := Subsingleton.elim _ _
  rw [hdec] at hunit ⊢
  refine loop_substitution_of_degree_blocks (J := Fin (r-1)) p e hpos hfin UX UZ hUX hUZ
    U ?_ hunit nx nz M ?_ ?_ ?_
  · rintro (i | ⟨q,l,i⟩) (j | ⟨t,k,j⟩) <;> rfl
  · intro i j
    rw [hM]
    rcases i with i | ⟨q,l,i⟩ <;> rcases j with j | ⟨t,k,j⟩ <;> rfl
  · let f : HX →ₗ[ℂ] (ℂ ⊗[ℚ] VB) := (decX.baseChange ℂ).comp
      (((complexBettiToTauCeti (TopCat.of (ComplexPoint X.over))).symm.trans
        (eulerBettiComparison X).symm).toLinearMap)
    have hf (i : Σ q, ιX q) : f (base i) = basisClass (.inl i) := by
      rw [hb i]
      rfl
    have hrow (i : Σ q, ιX q) (j : K)
        (hj : j ∉ Set.range (Sum.inl : (Σ q, ιX q) → K)) : U (.inl i) j = 0 := by
      cases j with
      | inl j => exact (hj ⟨j, rfl⟩).elim
      | inr j => rfl
    refine descendant_equivariance_of_embedded_block X base deg p hp DX e hpos hfin
      (fun d => (d.val, 0)) (fun _ => 1) U hpar basisClass hlin (action pt).toLinearMap hact
      Sum.inl Sum.inl_injective UX hUX (fun _ _ => rfl) hrow (fun i => i.1)
      (fun i => ⟨_, hb i⟩) hdX f hf c₀ (fun _ => 0) (fun _ => 0) 0
      (by simp) (by simp) MX ptX ?_ (congrFun hconst) ?_ (by convert hnX.1)
    · intro x
      exact (hx x).trans (congrArg f (by rfl))
    simpa only [map_zero, add_zero, sub_zero] using hMX
  intro l
  let embZ (i : Σ q, ιZ q) : K := .inr ⟨i.1,l,i.2⟩
  have hi : Function.Injective embZ := by
    rintro ⟨a,i⟩ ⟨b,j⟩ hij
    cases hij
    rfl
  have hblock (i j : Σ q, ιZ q) : U (embZ i) (embZ j) = UZ i j := by
    simp only [U, embZ, Matrix.of_apply, ite_true]
  have hrow (i : Σ q, ιZ q) (j : K) (hj : j ∉ Set.range embZ) : U (embZ i) j = 0 := by
    rcases j with j | ⟨q,k,j⟩
    · rfl
    · have hne : l ≠ k := by
        rintro rfl
        exact hj ⟨⟨q,j⟩, rfl⟩
      exact ite_eq_right hne
  let t : HC →ₗ[ℂ] (ℂ ⊗[ℚ] VB) := ((decZ l).baseChange ℂ).comp
    (((complexBettiToTauCeti TC).symm.trans (eulerBettiComparison cn.1).symm).toLinearMap)
  have ht (i : Σ q, ιZ q) : t (center i) = basisClass (embZ i) := by
    rw [hc i]
    rfl
  have hhom (i : Σ q, ιZ q) : ∃ x, center i = DirectSum.of _ i.1 x :=
    ⟨_, (hc i).trans (ordinaryCohomologyPullback_of _ _ _)⟩
  let a : ℂ := ((r-1 : ℕ) : ℂ) * lambdaPhase r l.val
  let hj : HC := ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
    (masterCenterBranchShift X I r hr codimension l)
  let stride : ℕ := if Even r then 1 else 2
  have hfix (x : HC) (hx : t x ∈ fixed) (i : Σ q, ιZ q) :
      ∑ j, UZ i j * center.repr x j = center.repr x i :=
    action_coordinates_of_embedded_basis basisClass hlin center embZ hi t ht
      (action pt).toLinearMap U hact UZ (fun i j => (hblock i j).symm) x x
      ((Offline.mem_hodgeGroupComplexFixedSubspace_iff VB HB _).mp hx pt) i
  obtain ⟨he, heq⟩ := centerMirrorOriginsFixed X I n r hr hrn codimension g frame one hOne P hP
  have hh : t hj ∈ fixed := by
    have hm := he l 0 l
    rw [(heq l).2.1] at hm
    exact hm
  have ha : t (a • (1 : HC)) ∈ fixed := by
    have hm := he l (-1) l
    rw [(heq l).1] at hm
    unfold a
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    rw [← neg_neg (t _), ← map_neg]
    exact fixed.neg_mem hm
  have hua (i : Σ q, ιZ q) :
      ∑ j, UZ i j * (a * center.repr (1 : HC) j) = a * center.repr (1 : HC) i := by
    simpa only [map_smul, Finsupp.smul_apply, smul_eq_mul] using hfix _ ha i
  let ex := masterFourierNovikovExponents X I r hr codimension g
  refine descendant_equivariance_of_embedded_block cn.1 center deg p hp DX e hpos hfin
    (fun d => ((ex.2.2 d).1.1, (stride : ℤ) * (ex.2.2 d).2))
    (fun d => Complex.exp (hScalar r l.val * ((ex.2.2 d).2 : ℂ))) U hpar basisClass hlin
    (action pt).toLinearMap hact embZ hi UZ hUZ hblock hrow (fun i => i.1) hhom hdZ t ht c₀
    (fun i => a * center.repr 1 i) (fun i => center.repr hj i) (-(stride : ℤ))
    hua (hfix hj hh) (MZ l) ptZ ?_ (congrFun hconst) (hMZ l) (by convert (hnZ l).1)
  intro z
  exact (hz l z).trans (congrArg t (by rfl))

end HodgeAtoms
