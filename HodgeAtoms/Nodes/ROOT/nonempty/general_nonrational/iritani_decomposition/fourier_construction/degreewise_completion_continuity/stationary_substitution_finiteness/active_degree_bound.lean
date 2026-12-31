module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.center_descendant_input_coefficient
public import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_j_function
public import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.master_center
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ample_curve_energy_public.AmpleRealDivisorClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.novikovCurveDegree
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_j_function.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective.api
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import HodgeAtoms.Nodes.change.fundamental_solution_unit_eq_j
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.homogeneity
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.homogeneity_apply
import HodgeAtoms.Nodes.«def».iritani.givental_shift_public.graded_recovery
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.hat_surjective.loop_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.degreewise_completion_continuity.stationary_substitution_finiteness.center_inverse_lambda_expansion_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_action_coordinates
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetModObj
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.monomial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.child2_expansion_unique
import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_shift

public noncomputable section

open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj AlgebraicGeometry DirectSum BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

namespace HodgeAtoms

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
set_option quotPrecheck false
local notation "Master[" X "," I "]" => masterBlowup (SmoothProjectiveComplexVariety.over X) I
local notation "Center[" X "," I "," r "," hr "," hc "]" => (masterCenterNormalData X I r hr hc).1

/-- At the origin `(d,m) = (0,0)`, the descendant input coefficient vanishes for every basis
cohomology class. -/
theorem centerDescendantInputCoefficient_zero_zero
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧ ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass (Master[X,I]).left) {K : ℕ}
    (frame : MasterEquivariantFrame X I g K)
    {J : Type} [Fintype J] [LinearOrder J]
    (φ : Module.Basis J ℂ (⨁ n : ℕ, Singular.Cohomology ℂ
      (TopCat.of (ComplexPoint (Center[X,I,r,hr,codimension]).over)) n))
    (degree : J → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (degree i) a) :
    letI : IsProjective (Master[X,I]).hom :=
      (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (Torus).X Master[X,I] := g.action
    letI : MulAction (𝟙_ (Over Base) ⟶ (Torus).X) (ComplexPoint Master[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
    letI : MulAction ℂˣ (ComplexPoint Master[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint Master[X,I]) := complexPoint_continuousSMul Master[X,I]
    let W : SmoothProjectiveComplexVariety := masterEquivariantTarget X I
    let F := ComplexPoint Master[X,I]
    let FZ := ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))
    let DW := effectiveNumericalCurveClasses (Master[X,I]).hom
    let BW := Fin K ×ₗ ℕ
    let BZ := J ×ₗ (ℕ ×ₗ ℤ)
    let MW := BW →₀ ℕ
    let HZ := OrdinaryCohomologyRing FZ ℂ
    let φZ := φ.map (complexBettiToTauCeti (TopCat.of FZ))
    let energy (d : DW) := ampleCurveEnergy (Master[X,I]).hom ω d.val
    let bulkWeight (b : BW) : ℤ := 2 - (frame.degree (ofLex b).1 : ℤ) - 2 * ((ofLex b).2 : ℤ)
    let lambdaPower (b : BZ) : ℤ := (ofLex (ofLex b).2).2
    let inputWeight (b : BZ) : ℤ :=
      2 - (degree (ofLex b).1 : ℤ) - 2 * ((ofLex (ofLex b).2).1 : ℤ) - 2 * lambdaPower b
    let survives (N : ℕ) (d : DW) (m : MW) : Prop :=
      energy d < (N : ℝ) ∧ ∀ b ∈ m.support, (ofLex b).2 < N ∧ m b < N
    ∀ (f : DW → MW → LocalizedBorelLoopCohomology F ℂ),
      MasterEquivariantJFunction X I g frame f →
    ∀ (expansion : DW → MW → LaurentSeries (LaurentPolynomial HZ)),
      (∀ d m, CenterInverseLambdaExpansion FZ
        (masterBorelRestrictionHom X.over I g (f d m)).2.1 (expansion d m)) →
    ∀ b : BZ,
      centerDescendantInputCoefficient φZ expansion (ofLex b).1 (ofLex (ofLex b).2).1
        (lambdaPower b) 0 0 = 0 := by
  intro W F FZ DW BW BZ MW HZ φZ energy bulkWeight lambdaPower inputWeight survives
    f hf expansion hexp b
  classical
  letI : IsProjective (Master[X,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (Torus).X Master[X,I] := g.action
  letI : MulAction (𝟙_ (Over Base) ⟶ (Torus).X) (ComplexPoint Master[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
  letI : MulAction ℂˣ F := MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ F := complexPoint_continuousSMul Master[X,I]
  letI : MulAction ℂˣ FZ := Action.instMulAction (Action.trivial (V := Type) ℂˣ FZ)
  letI : ContinuousSMul ℂˣ FZ := trivialTorusAction_continuousSMul FZ
  let H := BorelCohomologyRing F ℂ
  letI : Module (Polynomial ℂ) H :=
    Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
  let bulk (a : BW) : H :=
    ((Polynomial.X : Polynomial ℂ) ^ (ofLex a).2) • frame.basis (ofLex a).1
  let odd (a : BW) : Bool := decide (frame.degree (ofLex a).1 % 2 = 1)
  rw [masterEquivariantJFunction_def] at hf
  dsimp only at hf
  obtain ⟨B, cor, hgeo, hinf⟩ := hf
  let B' : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H := B
  let cor' : DW → ℕ → List H → Module.Dual (Polynomial ℂ) H := cor
  have hinf' : ∀ (d : DW) (m : MW), BorelLoopExpansionAtInfinity F ℂ (f d m)
      (fun i : ℤ => if i ≤ 0 then equivariantGenusZeroJFunction B' 1 bulk odd cor' d m (-i).toNat else 0) :=
    hinf
  have hself : ∀ j : ℕ, equivariantGenusZeroJFunction B' 1 bulk odd cor' 0 0 j =
      if j = 0 then (1 : H) else 0 := by
    intro j
    cases j with
    | zero => simp [equivariantGenusZeroJFunction]
    | succ k => simp [equivariantGenusZeroJFunction]
  let seqJ : ℤ → H := fun i =>
    if i ≤ 0 then equivariantGenusZeroJFunction B' 1 bulk odd cor' 0 0 (-i).toNat else 0
  have hseq : seqJ = fun i : ℤ => if i = 0 then (1 : H) else 0 := by
    funext i
    dsimp only [seqJ]
    by_cases hi : i ≤ 0
    · rw [if_pos hi, hself (-i).toNat]
      by_cases hiz : i = 0
      · subst hiz
        simp
      · have hpos : 0 < -i := by omega
        have hne : (-i).toNat ≠ 0 := by
          intro h0
          have hcast : ((-i).toNat : ℤ) = -i := Int.toNat_of_nonneg (le_of_lt hpos)
          rw [h0] at hcast
          omega
        rw [if_neg hne, if_neg hiz]
    · rw [if_neg hi, if_neg (by omega : i ≠ 0)]
  have hone : BorelLoopExpansionAtInfinity F ℂ (1 : LocalizedBorelLoopCohomology F ℂ)
      (fun i : ℤ => if i = 0 then (1 : H) else 0) := by
    have h := borelPolynomialExpansionAtInfinity F ℂ (1 : BorelLoopCohomologyRing F ℂ)
    have h1 : (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
        (1 : BorelLoopCohomologyRing F ℂ) = (1 : LocalizedBorelLoopCohomology F ℂ) :=
      (Algebra.TensorProduct.one_def).symm
    have hseq1 : (fun i : ℤ => if 0 ≤ i then
        (1 : BorelLoopCohomologyRing F ℂ).coeff i.toNat else 0) =
        fun i : ℤ => if i = 0 then (1 : H) else 0 := by
      funext i
      by_cases hi : 0 ≤ i
      · rw [if_pos hi]
        change (1 : Polynomial H).coeff i.toNat = _
        rw [Polynomial.coeff_one]
        by_cases hiz : i = 0
        · subst hiz
          simp
        · have hpos : 0 < i := lt_of_le_of_ne hi (Ne.symm hiz)
          have hne : i.toNat ≠ 0 := by
            intro h0
            have hcast : (i.toNat : ℤ) = i := Int.toNat_of_nonneg hi
            rw [h0] at hcast
            omega
          simp [hne, hiz]
      · rw [if_neg hi, if_neg (by omega : i ≠ 0)]
    rw [h1, hseq1] at h
    exact h
  have hinf00 : BorelLoopExpansionAtInfinity F ℂ (f 0 0) seqJ := hinf' 0 0
  rw [hseq] at hinf00
  have hf00 : f 0 0 = 1 :=
    borelLoopExpansionAtInfinity_eq_of_same F ℂ hinf00 hone
  have hrest1 : (masterBorelRestrictionHom X.over I g (f 0 0)).2.1 = 1 := by
    rw [hf00, map_one]
    rfl
  have hexp00 : CenterInverseLambdaExpansion FZ
      (1 : LocalizedBorelLoopCohomology FZ ℂ) (expansion 0 0) := by
    have h0 : CenterInverseLambdaExpansion FZ
        (masterBorelRestrictionHom X.over I g (f 0 0)).2.1 (expansion 0 0) := hexp 0 0
    rw [hrest1] at h0
    exact h0
  have hmono : CenterInverseLambdaExpansion FZ (1 : LocalizedBorelLoopCohomology FZ ℂ)
      (HahnSeries.single (0 : ℤ) (1 : LaurentPolynomial (OrdinaryCohomologyRing FZ ℂ))) := by
    have h := centerInverseLambdaExpansion_monomial FZ (1 : OrdinaryCohomologyRing FZ ℂ) 0
    simpa using h
  have huniq : expansion 0 0 =
      HahnSeries.single (0 : ℤ) (1 : LaurentPolynomial (OrdinaryCohomologyRing FZ ℂ)) :=
    centerInverseLambdaExpansion_unique FZ _ _ _ hexp00 hmono
  have hcoef : ∀ (j m : ℤ),
      ((HahnSeries.single (0 : ℤ) (1 : LaurentPolynomial (OrdinaryCohomologyRing FZ ℂ))).coeff j).coeff m =
        if j = 0 ∧ m = 0 then (1 : OrdinaryCohomologyRing FZ ℂ) else 0 := by
    intro j m
    by_cases hj : j = 0
    · subst hj
      by_cases hm : m = 0
      · subst hm
        simp
      · simp [hm]
    · simp [hj]
  let n := (ofLex (ofLex b).2).1
  let k := lambdaPower b
  have hval : (((HahnSeries.single (0 : ℤ)
        (1 : LaurentPolynomial (OrdinaryCohomologyRing FZ ℂ))).coeff (-k)).coeff ((n : ℤ) - 1)) =
      if n = 1 ∧ k = 0 then (1 : OrdinaryCohomologyRing FZ ℂ) else 0 := by
    rw [hcoef (-k) ((n : ℤ) - 1)]
    have hcond : (-k = 0 ∧ (n : ℤ) - 1 = 0) ↔ (n = 1 ∧ k = 0) := by
      omega
    by_cases h : n = 1 ∧ k = 0
    · rw [if_pos (hcond.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hcond.mp h')), if_neg h]
  rw [centerDescendantInputCoefficient_apply, huniq, hval]
  by_cases h : n = 1 ∧ k = 0
  · simp [h, n, k]
  · simp [h, n, k]

/-- A basis coordinate of a homogeneous direct-sum class cannot be nonzero when the
corresponding cohomological component of the class is zero. -/
theorem homogeneous_basis_repr_ne_zero_component
    {J : Type} [Fintype J] {F : Type} [TopologicalSpace F]
    (φ : Module.Basis J ℂ (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of F) n))
    (degree : J → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (degree i) a)
    (u : OrdinaryCohomologyRing F ℂ) (i : J)
    (h : (φ.map (complexBettiToTauCeti (TopCat.of F))).repr u i ≠ 0) :
    u (degree i) ≠ 0 := by
  classical
  let φZ := φ.map (complexBettiToTauCeti (TopCat.of F))
  have hpure : ∀ j q, q ≠ degree j → (φZ j) q = 0 := by
    intro j q hq
    obtain ⟨a, ha⟩ := hφ j
    have hφZj : φZ j = DirectSum.of _ (degree j)
        ((complexBettiCompare (TopCat.of F) (degree j)).symm a) := by
      rw [show φZ j = complexBettiToTauCeti (TopCat.of F) (φ j) from by
        simp [φZ, Module.Basis.map_apply], ha]
      rw [complexBettiToTauCeti, DirectSum.coe_congrLinearEquiv]
      exact DirectSum.lmap_of _ _ _
    rw [hφZj]
    exact DirectSum.of_eq_of_ne _ _ _ hq
  intro hzero
  let S : Finset J := Finset.univ.filter (fun j => degree j = degree i)
  let v : OrdinaryCohomologyRing F ℂ := ∑ j ∈ S, φZ.repr u j • φZ j
  have hv_q : ∀ q, q ≠ degree i → v q = 0 := by
    intro q hq
    change (∑ j ∈ S, φZ.repr u j • φZ j) q = 0
    rw [DFinsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro j hj
    have hdeg : degree j = degree i := (Finset.mem_filter.mp hj).2
    rw [DirectSum.smul_apply]
    have hqj : q ≠ degree j := by omega
    rw [hpure j q hqj, smul_zero]
  have hv_deg : v (degree i) = 0 := by
    have hsum_eval : u (degree i) = ∑ j : J, φZ.repr u j • (φZ j (degree i)) := by
      conv_lhs => rw [← φZ.sum_repr u]
      change (∑ j : J, φZ.repr u j • φZ j) (degree i) = _
      rw [DFinsupp.finsetSum_apply]
      apply Finset.sum_congr rfl
      intro j _
      rw [DirectSum.smul_apply]
    have hfilter : ∑ j : J, φZ.repr u j • (φZ j (degree i)) =
        ∑ j ∈ S, φZ.repr u j • (φZ j (degree i)) := by
      symm
      rw [show S = Finset.univ.filter (fun j => degree j = degree i) from rfl, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hdeg : degree j = degree i
      · simp [hdeg]
      · have hqj : degree i ≠ degree j := Ne.symm hdeg
        rw [if_neg hdeg, hpure j (degree i) hqj, smul_zero]
    have hv_eval : v (degree i) = ∑ j ∈ S, φZ.repr u j • (φZ j (degree i)) := by
      change (∑ j ∈ S, φZ.repr u j • φZ j) (degree i) = _
      rw [DFinsupp.finsetSum_apply]
      apply Finset.sum_congr rfl
      intro j _
      rw [DirectSum.smul_apply]
    rw [hv_eval, ← hfilter, ← hsum_eval, hzero]
  have hv_zero : v = 0 := by
    apply DFinsupp.ext
    intro q
    by_cases hq : q = degree i
    · subst hq
      exact hv_deg
    · exact hv_q q hq
  have hrepr_zero : φZ.repr v = 0 := by rw [hv_zero, map_zero]
  have hrepr_v : φZ.repr v i = φZ.repr u i := by
    have hmapv : φZ.repr v = ∑ j ∈ S, φZ.repr u j • φZ.repr (φZ j) := by
      simp [v, map_sum, map_smul]
    rw [hmapv]
    rw [Finsupp.finsetSum_apply]
    have hi_mem : i ∈ S := by simp [S]
    rw [Finset.sum_eq_single i]
    · rw [Module.Basis.repr_self]
      simp
    · intro j hj hji
      rw [Module.Basis.repr_self]
      simp [Finsupp.single_apply, hji]
    · intro hnot
      exact absurd hi_mem hnot
  have : φZ.repr u i = 0 := by
    have := congrArg (fun f : J →₀ ℂ => f i) hrepr_zero
    simpa [hrepr_v] using this
  exact h this

/-- A nonzero descendant input coefficient sits at the degree forced by the input weight. -/
theorem centerDescendantInputCoefficient_inputWeight_eq
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧ ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass (Master[X,I]).left) {K : ℕ}
    (frame : MasterEquivariantFrame X I g K)
    {J : Type} [Fintype J] [LinearOrder J]
    (φ : Module.Basis J ℂ (⨁ n : ℕ, Singular.Cohomology ℂ
      (TopCat.of (ComplexPoint (Center[X,I,r,hr,codimension]).over)) n))
    (degree : J → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (degree i) a) :
    letI : IsProjective (Master[X,I]).hom :=
      (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (Torus).X Master[X,I] := g.action
    letI : MulAction (𝟙_ (Over Base) ⟶ (Torus).X) (ComplexPoint Master[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
    letI : MulAction ℂˣ (ComplexPoint Master[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint Master[X,I]) := complexPoint_continuousSMul Master[X,I]
    let W : SmoothProjectiveComplexVariety := masterEquivariantTarget X I
    let F := ComplexPoint Master[X,I]
    let FZ := ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))
    let DW := effectiveNumericalCurveClasses (Master[X,I]).hom
    let BW := Fin K ×ₗ ℕ
    let BZ := J ×ₗ (ℕ ×ₗ ℤ)
    let MW := BW →₀ ℕ
    let HZ := OrdinaryCohomologyRing FZ ℂ
    let φZ := φ.map (complexBettiToTauCeti (TopCat.of FZ))
    let energy (d : DW) := ampleCurveEnergy (Master[X,I]).hom ω d.val
    let bulkWeight (b : BW) : ℤ := 2 - (frame.degree (ofLex b).1 : ℤ) - 2 * ((ofLex b).2 : ℤ)
    let lambdaPower (b : BZ) : ℤ := (ofLex (ofLex b).2).2
    let inputWeight (b : BZ) : ℤ :=
      2 - (degree (ofLex b).1 : ℤ) - 2 * ((ofLex (ofLex b).2).1 : ℤ) - 2 * lambdaPower b
    let survives (N : ℕ) (d : DW) (m : MW) : Prop :=
      energy d < (N : ℝ) ∧ ∀ b ∈ m.support, (ofLex b).2 < N ∧ m b < N
    ∀ (f : DW → MW → LocalizedBorelLoopCohomology F ℂ),
      MasterEquivariantJFunction X I g frame f →
    ∀ (expansion : DW → MW → LaurentSeries (LaurentPolynomial HZ)),
      (∀ d m, CenterInverseLambdaExpansion FZ
        (masterBorelRestrictionHom X.over I g (f d m)).2.1 (expansion d m)) →
    ∀ (b : BZ) (d : DW) (m : MW),
      centerDescendantInputCoefficient φZ expansion (ofLex b).1 (ofLex (ofLex b).2).1
        (lambdaPower b) d m ≠ 0 →
      inputWeight b =
        novikovCurveDegree W d + m.sum (fun c count => (count : ℤ) * bulkWeight c) := by
  intro W F FZ DW BW BZ MW HZ φZ energy bulkWeight lambdaPower inputWeight survives
    f hf expansion hexp b d m ha
  classical
  letI : IsProjective (Master[X,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (Torus).X Master[X,I] := g.action
  letI : MulAction (𝟙_ (Over Base) ⟶ (Torus).X) (ComplexPoint Master[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
  letI : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X W.over :=
    masterTargetModObj g
  letI : MulAction ℂˣ (ComplexPoint W.over) := masterTargetMulAction g
  letI : ContinuousSMul ℂˣ (ComplexPoint W.over) := masterTarget_continuousSMul g
  letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W.over) ℂ) :=
    Module.compHom (BorelCohomologyRing (ComplexPoint W.over) ℂ)
      (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
  letI : MulAction ℂˣ F := masterTargetMulAction g
  letI : ContinuousSMul ℂˣ F := masterTarget_continuousSMul g
  letI : MulAction ℂˣ FZ := Action.instMulAction (Action.trivial (V := Type) ℂˣ FZ)
  letI : ContinuousSMul ℂˣ FZ := trivialTorusAction_continuousSMul FZ
  let H := BorelCohomologyRing F ℂ
  letI : Module (Polynomial ℂ) H :=
    Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
  let bulk (a : BW) : H :=
    ((Polynomial.X : Polynomial ℂ) ^ (ofLex a).2) • frame.basis (ofLex a).1
  let odd (a : BW) : Bool := decide (frame.degree (ofLex a).1 % 2 = 1)
  have hfJ : MasterEquivariantJFunction X I g frame f := hf
  rw [masterEquivariantJFunction_def] at hf
  dsimp only at hf
  obtain ⟨B, cor, hgeo, hinf⟩ := hf
  let B' : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H := B
  let cor' : DW → ℕ → List H → Module.Dual (Polynomial ℂ) H := cor
  have hinf' : ∀ (d' : DW) (m' : MW), BorelLoopExpansionAtInfinity F ℂ (f d' m')
      (fun i : ℤ => if i ≤ 0 then equivariantGenusZeroJFunction B' 1 bulk odd cor' d' m' (-i).toNat else 0) :=
    hinf
  let bulkDeg (c : BW) : ℕ := frame.degree (ofLex c).1 + 2 * (ofLex c).2
  have hbulk_pure : ∀ (c : BW) (q : ℕ), q ≠ bulkDeg c → (bulk c) q = 0 := by
    intro c q hq
    obtain ⟨a, ha⟩ := borelLambda_pow_mul_component F
      (frame.basis (ofLex c).1) (frame.degree (ofLex c).1)
      (frame.homogeneous (ofLex c).1) (ofLex c).2
    have hsmul : ((Polynomial.X : Polynomial ℂ) ^ (ofLex c).2) • frame.basis (ofLex c).1 =
        (borelLambda F ℂ) ^ (ofLex c).2 * frame.basis (ofLex c).1 := by
      change Polynomial.aeval (R := ℂ) (borelLambda F ℂ)
          ((Polynomial.X : Polynomial ℂ) ^ (ofLex c).2) * frame.basis (ofLex c).1 = _
      simp
    dsimp only [bulk]
    rw [hsmul, ha]
    exact DirectSum.of_eq_of_ne _ _ _ (by simpa [bulkDeg] using hq)
  have hodd : odd = fun c : BW => decide (bulkDeg c % 2 = 1) := by
    funext c
    have hmod : bulkDeg c % 2 = frame.degree (ofLex c).1 % 2 := by
      simp only [bulkDeg]
      omega
    change decide (frame.degree (ofLex c).1 % 2 = 1) = decide (bulkDeg c % 2 = 1)
    rw [hmod]
  have hbulkWeight : ∀ c : BW, 2 - (bulkDeg c : ℤ) = bulkWeight c := by
    intro c
    simp only [bulkDeg, bulkWeight]
    push_cast
    ring
  let C : ℤ := -novikovCurveDegree W d -
    m.sum (fun c count => (count : ℤ) * bulkWeight c)
  have hbar : ∀ (i : ℤ) (k : ℕ),
      ((if i ≤ 0 then equivariantGenusZeroJFunction B' 1 bulk odd cor' d m (-i).toNat else 0) k ≠ 0) →
      (k : ℤ) = C - 2 * i := by
    intro i k hk
    by_cases hi : i ≤ 0
    · rw [if_pos hi] at hk
      have hj_cast : ((-i).toNat : ℤ) = -i := Int.toNat_of_nonneg (by omega)
      cases hz : (-i).toNat with
      | zero =>
        have hi0 : i = 0 := by omega
        have hJ0 : equivariantGenusZeroJFunction B' 1 bulk odd cor' d m 0 =
            if d = 0 ∧ m = 0 then (1 : H) else 0 := by
          rw [← fundamentalSolutionUnitEqJ B' 1 bulk odd cor' d m 0]
          exact genusZeroFundamentalSolution_zero B' bulk odd cor' 1 false d m
        rw [hz] at hk
        rw [hJ0] at hk
        by_cases hdm : d = 0 ∧ m = 0
        · rw [if_pos hdm] at hk
          have hk0 : k = 0 := by
            by_contra hkne
            apply hk
            rw [DirectSum.one_def]
            exact DirectSum.of_eq_of_ne 0 k _ hkne
          subst hi0
          subst hk0
          dsimp only [C]
          rw [hdm.1, hdm.2]
          simp [bulkWeight]
          exact map_zero (novikovCurveDegree W)
        · rw [if_neg hdm] at hk
          exact absurd rfl hk
      | succ k' =>
        rw [hz] at hk
        have hi_eq : i = -((k' + 1 : ℕ) : ℤ) := by omega
        have hfs : (genusZeroFundamentalSolution B' bulk odd cor'
            (1 : H) false d m (k' + 1)) k ≠ 0 := by
          rw [fundamentalSolutionUnitEqJ B' 1 bulk odd cor' d m (k' + 1)]
          exact hk
        have hfs' : (genusZeroFundamentalSolution B' bulk
              (fun c : BW => decide (bulkDeg c % 2 = 1)) cor'
              (1 : H) (decide (0 % 2 = 1)) d m (k' + 1)) k ≠ 0 := by
          rw [← hodd]
          simpa using hfs
        have hgeo' : GeometricBorelFundamentalSolutionInputs W B' cor' := hgeo
        have hpair : ∀ x y : H,
            IsGeometricBorelDescendantValue W 3 0 ![x, y, 1] (fun _ => 0) (B' x y) := by
          have hh := hgeo'
          dsimp only [GeometricBorelFundamentalSolutionInputs] at hh
          exact hh.1
        have hcor : ∀ (k' : ℕ) (xs : List H) (b : H),
            IsGeometricBorelDescendantValue W (xs ++ [b]).length d (xs ++ [b]).get
              (fun i => if i.val = xs.length then k' else 0) (cor' d k' xs b) := by
          have hh := hgeo'
          dsimp only [GeometricBorelFundamentalSolutionInputs] at hh
          exact hh.2 d
        have hdeg := genusZeroFundamentalSolution_coeff_eq_of_ne
          (Y := W) (degree := bulkDeg) (bulk := bulk) (d := d) (m := m)
          hbulk_pure B' cor' hpair hcor (1 : H) 0
          (by
            intro q hq
            rw [DirectSum.one_def]
            exact DirectSum.of_eq_of_ne 0 q _ hq)
          k' k hfs'
        have hsum_bw : m.sum (fun i c => (c : ℤ) * (2 - (bulkDeg i : ℤ))) =
            m.sum (fun c count => (count : ℤ) * bulkWeight c) := by
          simp only [hbulkWeight]
        change (k : ℤ) = C - 2 * i
        rw [hdeg, hsum_bw]
        simp only [C]
        rw [hi_eq]
        ring
    · rw [if_neg hi] at hk
      exact absurd rfl hk
  have hfmem : f d m ∈ localizedBorelLoopDegree F ℂ C :=
    localizedBorelLoopDegree_of_expansionAtInfinity F (f d m)
      (fun i : ℤ => if i ≤ 0 then equivariantGenusZeroJFunction B' 1 bulk odd cor' d m (-i).toNat else 0)
      C (hinf' d m) hbar
  have hxmem : (masterBorelRestrictionHom X.over I g (f d m)).2.1 ∈
      localizedBorelLoopDegree FZ ℂ C := by
    have h := (masterBorelRestrictionHom_mem_degree X I r hr codimension g ω
      (fun _ : {a : ℕ // 0 < a} => (0 : ℕ)) C (f d m) hfmem).2.1
    simpa only [FZ, Center] using h
  have hdm : ¬(d = 0 ∧ m = 0) := by
    intro hdm
    apply ha
    have hzero := centerDescendantInputCoefficient_zero_zero
      X I r hr codimension g ω frame φ degree hφ f hfJ expansion hexp b
    rw [hdm.1, hdm.2]
    exact hzero
  let i := (ofLex b).1
  let n := (ofLex (ofLex b).2).1
  let u : OrdinaryCohomologyRing FZ ℂ :=
    ((expansion d m).coeff (-lambdaPower b)).coeff ((n : ℤ) - 1)
  have hu_ne : φZ.repr u i ≠ 0 := by
    rw [centerDescendantInputCoefficient_apply] at ha
    split_ifs at ha with hc
    · exact absurd ⟨hc.1, hc.2.1⟩ hdm
    · simpa only [u, i, n, sub_zero] using ha
  have hu_ne' : u (degree i) ≠ 0 := by
    apply homogeneous_basis_repr_ne_zero_component (F := FZ) (φ := φ)
      (degree := degree) (hφ := hφ)
    exact hu_ne
  have hdeg_eq := centerInverseLambdaExpansion_coeff_degree_eq FZ
    (masterBorelRestrictionHom X.over I g (f d m)).2.1 C (expansion d m)
    hxmem (hexp d m) (-lambdaPower b) ((n : ℤ) - 1) (degree i) (by
      simpa only [u, n, i] using hu_ne')
  have hdone : inputWeight b = novikovCurveDegree W d +
      m.sum (fun c count => (count : ℤ) * bulkWeight c) := by
    simp only [C, inputWeight, lambdaPower, i, n] at hdeg_eq ⊢
    omega
  exact hdone

/-- Only finitely many pairs `(d, m)` survive a fixed energy, lambda and degree cutoff. -/
theorem survives_finite
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧ ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass (Master[X,I]).left) {K : ℕ}
    (frame : MasterEquivariantFrame X I g K)
    {J : Type} [Fintype J] [LinearOrder J]
    (φ : Module.Basis J ℂ (⨁ n : ℕ, Singular.Cohomology ℂ
      (TopCat.of (ComplexPoint (Center[X,I,r,hr,codimension]).over)) n))
    (degree : J → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (degree i) a) :
    letI : IsProjective (Master[X,I]).hom :=
      (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (Torus).X Master[X,I] := g.action
    letI : MulAction (𝟙_ (Over Base) ⟶ (Torus).X) (ComplexPoint Master[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
    letI : MulAction ℂˣ (ComplexPoint Master[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint Master[X,I]) := complexPoint_continuousSMul Master[X,I]
    let W : SmoothProjectiveComplexVariety := masterEquivariantTarget X I
    let F := ComplexPoint Master[X,I]
    let FZ := ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))
    let DW := effectiveNumericalCurveClasses (Master[X,I]).hom
    let BW := Fin K ×ₗ ℕ
    let BZ := J ×ₗ (ℕ ×ₗ ℤ)
    let MW := BW →₀ ℕ
    let HZ := OrdinaryCohomologyRing FZ ℂ
    let φZ := φ.map (complexBettiToTauCeti (TopCat.of FZ))
    let energy (d : DW) := ampleCurveEnergy (Master[X,I]).hom ω d.val
    let bulkWeight (b : BW) : ℤ := 2 - (frame.degree (ofLex b).1 : ℤ) - 2 * ((ofLex b).2 : ℤ)
    let lambdaPower (b : BZ) : ℤ := (ofLex (ofLex b).2).2
    let inputWeight (b : BZ) : ℤ :=
      2 - (degree (ofLex b).1 : ℤ) - 2 * ((ofLex (ofLex b).2).1 : ℤ) - 2 * lambdaPower b
    let survives (N : ℕ) (d : DW) (m : MW) : Prop :=
      energy d < (N : ℝ) ∧ ∀ b ∈ m.support, (ofLex b).2 < N ∧ m b < N
    ∀ N : ℕ, {x : DW × MW | survives N x.1 x.2}.Finite := by
  intro W F FZ DW BW BZ MW HZ φZ energy bulkWeight lambdaPower inputWeight survives N
  classical
  letI : IsProjective (Master[X,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (Torus).X Master[X,I] := g.action
  letI : MulAction (𝟙_ (Over Base) ⟶ (Torus).X) (ComplexPoint Master[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
  letI : MulAction ℂˣ F := MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ F := complexPoint_continuousSMul Master[X,I]
  have hD : {d : DW | energy d < (N : ℝ)}.Finite :=
    (HodgeAtoms.BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite (Master[X,I]).hom ω).2 (N : ℝ)
  have hM : {m : MW | ∀ b ∈ m.support, (ofLex b).2 < N ∧ m b < N}.Finite := by
    let S : Set BW := {b | (ofLex b).2 < N}
    have hS : S.Finite := by
      let gS : BW → Fin K × Option (Fin N) := fun b =>
        ((ofLex b).1, dite ((ofLex b).2 < N) (fun h => some ⟨(ofLex b).2, h⟩) (fun _ => none))
      have himg : (gS '' S).Finite :=
        Set.finite_univ.subset (Set.subset_univ (gS '' S))
      have hinj : Set.InjOn gS S := by
        intro b1 hb1 b2 hb2 h
        have hb1' : (ofLex b1).2 < N := hb1
        have hb2' : (ofLex b2).2 < N := hb2
        dsimp only [gS] at h
        have h1 : (ofLex b1).1 = (ofLex b2).1 := congrArg (fun p => p.1) h
        have hs := congrArg (fun p => p.2) h
        rw [dite_eq_left hb1', dite_eq_left hb2'] at hs
        have h2 : (ofLex b1).2 = (ofLex b2).2 := by
          have hs' : (⟨(ofLex b1).2, hb1'⟩ : Fin N) = ⟨(ofLex b2).2, hb2'⟩ :=
            Option.some.inj hs
          exact congrArg Fin.val hs'
        exact ofLex_inj.mp (Prod.ext h1 h2)
      exact Set.Finite.of_finite_image himg hinj
    haveI : Finite S := Set.finite_coe_iff.mpr hS
    let gM : {m : MW | ∀ b ∈ m.support, (ofLex b).2 < N ∧ m b < N} →
        (S → Option (Fin N)) := fun m s =>
      dite (m.1 s.1 = 0) (fun _ => none)
        (fun h => some ⟨m.1 s.1, (m.2 s.1 (Finsupp.mem_support_iff.mpr h)).2⟩)
    have hinjM : Function.Injective gM := by
      intro m1 m2 h
      apply Subtype.ext
      apply Finsupp.ext
      intro b
      by_cases hb : (ofLex b).2 < N
      · let s : S := ⟨b, hb⟩
        have hs := congrFun h s
        dsimp only [gM] at hs
        by_cases h1 : m1.1 b = 0 <;> by_cases h2 : m2.1 b = 0
        · rw [h1, h2]
        · rw [dite_eq_left h1, dite_eq_right h2] at hs
          simp at hs
        · rw [dite_eq_right h1, dite_eq_left h2] at hs
          simp at hs
        · rw [dite_eq_right h1, dite_eq_right h2] at hs
          have hs' : (⟨m1.1 b, (m1.2 b (Finsupp.mem_support_iff.mpr h1)).2⟩ : Fin N) =
              ⟨m2.1 b, (m2.2 b (Finsupp.mem_support_iff.mpr h2)).2⟩ :=
            Option.some.inj hs
          exact congrArg Fin.val hs'
      · have hzero1 : m1.1 b = 0 := by
          by_contra hne
          exact hb (m1.2 b (Finsupp.mem_support_iff.mpr hne)).1
        have hzero2 : m2.1 b = 0 := by
          by_contra hne
          exact hb (m2.2 b (Finsupp.mem_support_iff.mpr hne)).1
        rw [hzero1, hzero2]
    haveI : Finite {m : MW | ∀ b ∈ m.support, (ofLex b).2 < N ∧ m b < N} :=
      Finite.of_injective gM hinjM
    exact Set.finite_coe_iff.mp inferInstance
  have hprod : ({d : DW | energy d < (N : ℝ)} ×ˢ
      {m : MW | ∀ b ∈ m.support, (ofLex b).2 < N ∧ m b < N}).Finite :=
    hD.prod hM
  exact hprod.subset (by
    rintro ⟨d, m⟩ h
    exact h)

/-- The first two finiteness assertions of stationary substitution finiteness: bounded-degree
active inputs and finite positive-lambda and bounded negative-lambda active sets. -/
theorem stationarySubstitutionFiniteness_conjunct1_and_2
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧ ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass (Master[X,I]).left) {K : ℕ}
    (frame : MasterEquivariantFrame X I g K)
    {J : Type} [Fintype J] [LinearOrder J]
    (φ : Module.Basis J ℂ (⨁ n : ℕ, Singular.Cohomology ℂ
      (TopCat.of (ComplexPoint (Center[X,I,r,hr,codimension]).over)) n))
    (degree : J → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (degree i) a) :
    letI : IsProjective (Master[X,I]).hom :=
      (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (Torus).X Master[X,I] := g.action
    letI : MulAction (𝟙_ (Over Base) ⟶ (Torus).X) (ComplexPoint Master[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
    letI : MulAction ℂˣ (ComplexPoint Master[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint Master[X,I]) := complexPoint_continuousSMul Master[X,I]
    let W : SmoothProjectiveComplexVariety := masterEquivariantTarget X I
    let F := ComplexPoint Master[X,I]
    let FZ := ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))
    let DW := effectiveNumericalCurveClasses (Master[X,I]).hom
    let BW := Fin K ×ₗ ℕ
    let BZ := J ×ₗ (ℕ ×ₗ ℤ)
    let MW := BW →₀ ℕ
    let HZ := OrdinaryCohomologyRing FZ ℂ
    let φZ := φ.map (complexBettiToTauCeti (TopCat.of FZ))
    let energy (d : DW) := ampleCurveEnergy (Master[X,I]).hom ω d.val
    let bulkWeight (b : BW) : ℤ := 2 - (frame.degree (ofLex b).1 : ℤ) - 2 * ((ofLex b).2 : ℤ)
    let lambdaPower (b : BZ) : ℤ := (ofLex (ofLex b).2).2
    let inputWeight (b : BZ) : ℤ :=
      2 - (degree (ofLex b).1 : ℤ) - 2 * ((ofLex (ofLex b).2).1 : ℤ) - 2 * lambdaPower b
    let survives (N : ℕ) (d : DW) (m : MW) : Prop :=
      energy d < (N : ℝ) ∧ ∀ b ∈ m.support, (ofLex b).2 < N ∧ m b < N
    ∀ (f : DW → MW → LocalizedBorelLoopCohomology F ℂ),
      MasterEquivariantJFunction X I g frame f →
    ∀ (expansion : DW → MW → LaurentSeries (LaurentPolynomial HZ)),
      (∀ d m, CenterInverseLambdaExpansion FZ
        (masterBorelRestrictionHom X.over I g (f d m)).2.1 (expansion d m)) →
    let a (b : BZ) : DW → MW → ℂ := centerDescendantInputCoefficient φZ expansion
      (ofLex b).1 (ofLex (ofLex b).2).1 (lambdaPower b)
    let active (N : ℕ) (b : BZ) : Prop :=
      ∃ d m, survives N d m ∧ a b d m ≠ 0
    (∀ N : ℕ, 1 ≤ N → ∃ L : ℕ, ∀ b, (L : ℤ) < |inputWeight b| → ¬ active N b) ∧
    (∀ N : ℕ, 1 ≤ N →
      {b : BZ | 0 ≤ lambdaPower b ∧ active N b}.Finite ∧
      ∀ P : ℤ, {b : BZ | lambdaPower b < 0 ∧ -lambdaPower b ≤ P ∧ active N b}.Finite) := by
  intro W F FZ DW BW BZ MW HZ φZ energy bulkWeight lambdaPower inputWeight survives
    f hf expansion hexp a active
  classical
  letI : IsProjective (Master[X,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (Torus).X Master[X,I] := g.action
  letI : MulAction (𝟙_ (Over Base) ⟶ (Torus).X) (ComplexPoint Master[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
  letI : MulAction ℂˣ F := MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ F := complexPoint_continuousSMul Master[X,I]
  have hC1 : ∀ N : ℕ, 1 ≤ N → ∃ L : ℕ, ∀ b : BZ,
      (L : ℤ) < |inputWeight b| → ¬ active N b := by
    intro N hN
    have hfin : {x : DW × MW | survives N x.1 x.2}.Finite :=
      survives_finite X I r hr codimension g ω frame φ degree hφ N
    let s : Finset (DW × MW) := hfin.toFinset
    let weight : DW × MW → ℕ := fun dm : DW × MW =>
      (novikovCurveDegree W dm.1 +
        dm.2.sum (fun c count => (count : ℤ) * bulkWeight c)).natAbs
    let L : ℕ := s.sup weight
    refine ⟨L, ?_⟩
    intro b hb hact
    obtain ⟨d, m, hsurv, hne⟩ := hact
    have hmem : (d, m) ∈ s := by
      change (d, m) ∈ hfin.toFinset
      exact hfin.mem_toFinset.mpr hsurv
    have hEq : inputWeight b = novikovCurveDegree W d +
        m.sum (fun c count => (count : ℤ) * bulkWeight c) :=
      centerDescendantInputCoefficient_inputWeight_eq
        X I r hr codimension g ω frame φ degree hφ f hf expansion hexp b d m hne
    have hle : weight (d, m) ≤ s.sup weight := Finset.le_sup (f := weight) hmem
    have hleZ : ((novikovCurveDegree W d +
        m.sum (fun c count => (count : ℤ) * bulkWeight c)).natAbs : ℤ) ≤ (L : ℤ) := by
      exact_mod_cast hle
    have hb_abs : (L : ℤ) < |inputWeight b| := hb
    rw [Int.abs_eq_natAbs, hEq] at hb_abs
    omega
  have hC2 : ∀ N : ℕ, 1 ≤ N →
      {b : BZ | 0 ≤ lambdaPower b ∧ active N b}.Finite ∧
      ∀ P : ℤ, {b : BZ | lambdaPower b < 0 ∧ -lambdaPower b ≤ P ∧ active N b}.Finite := by
    intro N hN
    obtain ⟨L, hL⟩ := hC1 N hN
    have hbound : ∀ b : BZ, active N b → |inputWeight b| ≤ (L : ℤ) := by
      intro b hact
      exact le_of_not_gt (fun hgt => hL b hgt hact)
    have he_inj : Function.Injective
        (fun b : BZ => ((ofLex b).1, ((ofLex (ofLex b).2).1, (ofLex (ofLex b).2).2))) := by
      intro b1 b2 h
      have h1 : (ofLex b1).1 = (ofLex b2).1 := congrArg (fun p => p.1) h
      have h2 := congrArg (fun p => p.2) h
      have h21 : (ofLex (ofLex b1).2).1 = (ofLex (ofLex b2).2).1 := congrArg (fun p => p.1) h2
      have h22 : (ofLex (ofLex b1).2).2 = (ofLex (ofLex b2).2).2 := congrArg (fun p => p.2) h2
      exact ofLex_inj.mp (Prod.ext h1 (ofLex_inj.mp (Prod.ext h21 h22)))
    have hpos : {b : BZ | 0 ≤ lambdaPower b ∧ active N b}.Finite := by
      let box : Set (J × (ℕ × ℤ)) :=
        (Set.univ : Set J) ×ˢ (Set.Icc (0 : ℕ) (L + 2) ×ˢ Set.Icc (0 : ℤ) ((L : ℤ) + 2))
      have hbox : box.Finite :=
        (Set.finite_univ : (Set.univ : Set J).Finite).prod
          ((Set.finite_Icc (0 : ℕ) (L + 2)).prod
            (Set.finite_Icc (0 : ℤ) ((L : ℤ) + 2)))
      have hsub : {b : BZ | 0 ≤ lambdaPower b ∧ active N b} ⊆
          (fun b : BZ => ((ofLex b).1, ((ofLex (ofLex b).2).1, (ofLex (ofLex b).2).2))) ⁻¹' box := by
        intro b hb
        rcases hb with ⟨hk0, hact⟩
        have hbnd := hbound b hact
        have hneg : -inputWeight b ≤ (L : ℤ) := by
          have h := (abs_le.mp hbnd).1
          omega
        have hdeg0 : (0 : ℤ) ≤ (degree (ofLex b).1 : ℤ) := by positivity
        simp only [lambdaPower] at hk0
        have hik : 2 * ((ofLex (ofLex b).2).1 : ℤ) + 2 * ((ofLex (ofLex b).2).2) ≤
            (L : ℤ) + 2 := by
          simp only [inputWeight, lambdaPower] at hneg
          omega
        have hn_bound : ((ofLex (ofLex b).2).1 : ℤ) ≤ (L : ℤ) + 2 := by omega
        have hk_bound : (ofLex (ofLex b).2).2 ≤ (L : ℤ) + 2 := by omega
        have hn_bound_nat : (ofLex (ofLex b).2).1 ≤ L + 2 := by
          exact_mod_cast hn_bound
        have hnI : ((ofLex (ofLex b).2).1) ∈ Set.Icc (0 : ℕ) (L + 2) :=
          ⟨Nat.zero_le _, hn_bound_nat⟩
        have hkI : (ofLex (ofLex b).2).2 ∈ Set.Icc (0 : ℤ) ((L : ℤ) + 2) :=
          ⟨hk0, hk_bound⟩
        refine ⟨trivial, ?_⟩
        exact ⟨hnI, hkI⟩
      exact (Set.Finite.preimage he_inj.injOn hbox).subset hsub
    refine ⟨hpos, ?_⟩
    intro P
    by_cases hP : P < 0
    · have hempty : {b : BZ | lambdaPower b < 0 ∧ -lambdaPower b ≤ P ∧ active N b} = ∅ := by
        ext b
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hklt, hkle, _⟩
        omega
      rw [hempty]
      exact Set.finite_empty
    · have hP0 : 0 ≤ P := le_of_not_gt hP
      let Q : ℕ := L + 2 + 2 * P.toNat
      let box : Set (J × (ℕ × ℤ)) :=
        (Set.univ : Set J) ×ˢ (Set.Icc (0 : ℕ) Q ×ˢ Set.Icc (-P) (-1))
      have hbox : box.Finite :=
        (Set.finite_univ : (Set.univ : Set J).Finite).prod
          ((Set.finite_Icc (0 : ℕ) Q).prod (Set.finite_Icc (-P) (-1)))
      have hsub : {b : BZ | lambdaPower b < 0 ∧ -lambdaPower b ≤ P ∧ active N b} ⊆
          (fun b : BZ => ((ofLex b).1, ((ofLex (ofLex b).2).1, (ofLex (ofLex b).2).2))) ⁻¹' box := by
        intro b hb
        rcases hb with ⟨hklt, hkle, hact⟩
        have hbnd := hbound b hact
        have hneg : -inputWeight b ≤ (L : ℤ) := by
          have h := (abs_le.mp hbnd).1
          omega
        have hdeg0 : (0 : ℤ) ≤ (degree (ofLex b).1 : ℤ) := by positivity
        have hPnat : (P.toNat : ℤ) = P := Int.toNat_of_nonneg hP0
        have hQ : (Q : ℤ) = (L : ℤ) + 2 + 2 * P := by
          simp only [Q]
          push_cast
          rw [hPnat]
        have hik : 2 * ((ofLex (ofLex b).2).1 : ℤ) + 2 * ((ofLex (ofLex b).2).2) ≤
            (L : ℤ) + 2 := by
          simp only [inputWeight, lambdaPower] at hneg
          omega
        simp only [lambdaPower] at hklt hkle
        have hk_ge : -P ≤ (ofLex (ofLex b).2).2 := by omega
        have hk_le : (ofLex (ofLex b).2).2 ≤ -1 := by omega
        have hn_bound : ((ofLex (ofLex b).2).1 : ℤ) ≤ (Q : ℤ) := by
          omega
        have hn_bound_nat : (ofLex (ofLex b).2).1 ≤ Q := by
          exact_mod_cast hn_bound
        have hnI : ((ofLex (ofLex b).2).1) ∈ Set.Icc (0 : ℕ) Q :=
          ⟨Nat.zero_le _, hn_bound_nat⟩
        have hkI : (ofLex (ofLex b).2).2 ∈ Set.Icc (-P) (-1) :=
          ⟨hk_ge, hk_le⟩
        refine ⟨trivial, ?_⟩
        exact ⟨hnI, hkI⟩
      exact (Set.Finite.preimage he_inj.injOn hbox).subset hsub
  exact ⟨hC1, hC2⟩

end HodgeAtoms
