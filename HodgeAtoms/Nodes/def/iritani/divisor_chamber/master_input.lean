module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.degreewise_completion_continuity.stationary_substitution_finiteness.active_degree_bound
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate.degree
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_j_function.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective.api
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value
import HodgeAtoms.Nodes.change.fundamental_solution_unit_eq_j
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.words.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_series_finiteness.equivariant_genus_zero_j_function
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.homogeneity
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.homogeneity_apply
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.hat_surjective.loop_degree
import HodgeAtoms.Nodes.«def».iritani.givental_shift_public.graded_recovery
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.zero
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetModObj
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.child2_expansion_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.degreewise_completion_continuity.stationary_substitution_finiteness.center_inverse_lambda_expansion_degree

public section
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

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
open scoped TensorProduct
/-- The common master input for both fixed divisors is normalized, alternating
in odd variables, and homogeneous in the localized loop grading. -/
theorem masterJ_line_data
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) {K : ℕ}
    (frame : MasterEquivariantFrame X I g K) :
    letI : IsProjective (Master[X,I]).hom :=
      (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (Torus).X Master[X,I] := g.action
    letI : MulAction (𝟙_ (Over Base) ⟶ (Torus).X) (ComplexPoint Master[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
    letI : MulAction ℂˣ (ComplexPoint Master[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint Master[X,I]) := complexPoint_continuousSMul Master[X,I]
    let DW := effectiveNumericalCurveClasses (Master[X,I]).hom
    let bulkWeight (b : Fin K ×ₗ ℕ) : ℤ :=
      2 - (frame.degree (ofLex b).1 : ℤ) - 2 * ((ofLex b).2 : ℤ)
    ∀ (f : DW → ((Fin K ×ₗ ℕ) →₀ ℕ) →
        LocalizedBorelLoopCohomology (ComplexPoint Master[X,I]) ℂ),
      MasterEquivariantJFunction X I g frame f →
      f 0 0 = 1 ∧
      (∀ d m, (∃ b, Odd (bulkWeight b) ∧ 1 < m b) → f d m = 0) ∧
      ∀ d m, f d m ∈ localizedBorelLoopDegree (ComplexPoint Master[X,I]) ℂ
        (-novikovCurveDegree (masterEquivariantTarget X I) d -
          m.sum (fun b n => (n : ℤ) * bulkWeight b)) := by
  intro DW bulkWeight f hf
  classical
  let W : SmoothProjectiveComplexVariety := masterEquivariantTarget X I
  let F := ComplexPoint Master[X,I]
  let _ : IsProjective (Master[X,I]).hom := (masterBlowupStableMapTarget X I).2.2
  let _ : ModObj (Torus).X Master[X,I] := g.action
  let _ : MulAction (𝟙_ (Over Base) ⟶ (Torus).X) (ComplexPoint Master[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
  let _ : MulAction ℂˣ (ComplexPoint Master[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let _ : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X W.over :=
    masterTargetModObj g
  let _ : MulAction ℂˣ (ComplexPoint W.over) := masterTargetMulAction g
  let _ : ContinuousSMul ℂˣ (ComplexPoint W.over) := masterTarget_continuousSMul g
  let _ : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W.over) ℂ) :=
    Module.compHom (BorelCohomologyRing (ComplexPoint W.over) ℂ)
      (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
  let _ : MulAction ℂˣ F := masterTargetMulAction g
  let _ : ContinuousSMul ℂˣ F := masterTarget_continuousSMul g
  let H := BorelCohomologyRing F ℂ
  let _ : Module (Polynomial ℂ) H :=
    Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
  let bulk (a : Fin K ×ₗ ℕ) : H :=
    ((Polynomial.X : Polynomial ℂ) ^ (ofLex a).2) • frame.basis (ofLex a).1
  let odd (a : Fin K ×ₗ ℕ) : Bool := decide (frame.degree (ofLex a).1 % 2 = 1)
  rw [masterEquivariantJFunction_def] at hf
  dsimp only at hf
  obtain ⟨B, cor, hgeo, hinf⟩ := hf
  let B' : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H := B
  let cor' : DW → ℕ → List H → Module.Dual (Polynomial ℂ) H := cor
  have hinf' : ∀ (d' : DW) (m' : (Fin K ×ₗ ℕ) →₀ ℕ), BorelLoopExpansionAtInfinity F ℂ (f d' m')
      (fun i : ℤ => if i ≤ 0 then equivariantGenusZeroJFunction B' 1 bulk odd cor' d' m' (-i).toNat else 0) :=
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
    · rw [ite_eq_left hi, hself (-i).toNat]
      by_cases hiz : i = 0
      · subst hiz
        simp
      · have hpos : 0 < -i := by omega
        have hne : (-i).toNat ≠ 0 := by
          intro h0
          have hcast : ((-i).toNat : ℤ) = -i := Int.toNat_of_nonneg (le_of_lt hpos)
          rw [h0] at hcast
          omega
        rw [ite_eq_right hne, ite_eq_right hiz]
    · rw [ite_eq_right hi, ite_eq_right (by omega : i ≠ 0)]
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
      · rw [ite_eq_left hi]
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
      · rw [ite_eq_right hi, ite_eq_right (by omega : i ≠ 0)]
    rw [h1, hseq1] at h
    exact h
  have hinf00 : BorelLoopExpansionAtInfinity F ℂ (f 0 0) seqJ := hinf' 0 0
  rw [hseq] at hinf00
  have hf00 : f 0 0 = 1 :=
    borelLoopExpansionAtInfinity_eq_of_same F ℂ hinf00 hone
  refine ⟨hf00,?_,?_⟩
  · intro d m hoddhyp
    obtain ⟨b, hb_odd, hb_lt⟩ := hoddhyp
    have hm_ne : m b ≠ 0 := by omega
    have hb_mem : b ∈ m.support := Finsupp.mem_support_iff.mpr hm_ne
    have hb_oddtrue : odd b = true := by
      obtain ⟨k, hk⟩ := hb_odd
      dsimp only [bulkWeight] at hk
      have hdeg : frame.degree (ofLex b).1 % 2 = 1 := by omega
      simp only [odd, hdeg, decide_true]
    have hdm0 : ¬ (d = 0 ∧ m = 0) := by
      rintro ⟨_, rfl⟩
      exact hm_ne Finsupp.zero_apply
    have hJ : ∀ k : ℕ, equivariantGenusZeroJFunction B' 1 bulk odd cor' d m k = 0 := by
      intro k
      cases k with
      | zero =>
        simp only [equivariantGenusZeroJFunction, hdm0, ite_false]
      | succ k' =>
        simp only [equivariantGenusZeroJFunction, hdm0, ite_false,
          descendantBulkCoefficient_of_repeated odd m
            (fun word => cor' d k' (1 :: word.map bulk)) ⟨b, hb_mem, hb_oddtrue, hb_lt⟩,
          map_zero]
    have hzero_seq : (fun i : ℤ =>
          if i ≤ 0 then equivariantGenusZeroJFunction B' 1 bulk odd cor' d m (-i).toNat else 0) =
        fun _ => 0 := by
      funext i
      by_cases hi : i ≤ 0
      · simp only [ite_eq_left hi]
        exact hJ (-i).toNat
      · simp [hi]
    have hinf0 : BorelLoopExpansionAtInfinity F ℂ (f d m) (fun _ => 0) :=
      hzero_seq ▸ hinf d m
    have hfm : f d m = 0 :=
      borelLoopExpansionAtInfinity_eq_of_same F ℂ hinf0 (borelLoopExpansionAtInfinity_zero F ℂ)
    exact hfm
  intro d m
  let bulkDeg (c : Fin K ×ₗ ℕ) : ℕ := frame.degree (ofLex c).1 + 2 * (ofLex c).2
  have hbulk_pure : ∀ (c : Fin K ×ₗ ℕ) (q : ℕ), q ≠ bulkDeg c → (bulk c) q = 0 := by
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
  have hodd : odd = fun c : Fin K ×ₗ ℕ => decide (bulkDeg c % 2 = 1) := by
    funext c
    have hmod : bulkDeg c % 2 = frame.degree (ofLex c).1 % 2 := by
      simp only [bulkDeg]
      omega
    change decide (frame.degree (ofLex c).1 % 2 = 1) = decide (bulkDeg c % 2 = 1)
    rw [hmod]
  have hbulkWeight : ∀ c : Fin K ×ₗ ℕ, 2 - (bulkDeg c : ℤ) = bulkWeight c := by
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
    · rw [ite_eq_left hi] at hk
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
        · rw [ite_eq_left hdm] at hk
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
        · rw [ite_eq_right hdm] at hk
          exact absurd rfl hk
      | succ k' =>
        rw [hz] at hk
        have hi_eq : i = -((k' + 1 : ℕ) : ℤ) := by omega
        have hfs : (genusZeroFundamentalSolution B' bulk odd cor'
            (1 : H) false d m (k' + 1)) k ≠ 0 := by
          rw [fundamentalSolutionUnitEqJ B' 1 bulk odd cor' d m (k' + 1)]
          exact hk
        have hfs' : (genusZeroFundamentalSolution B' bulk
              (fun c : Fin K ×ₗ ℕ => decide (bulkDeg c % 2 = 1)) cor'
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
    · rw [ite_eq_right hi] at hk
      exact absurd rfl hk
  have hfmem : f d m ∈ localizedBorelLoopDegree F ℂ C :=
    localizedBorelLoopDegree_of_expansionAtInfinity F (f d m)
      (fun i : ℤ => if i ≤ 0 then equivariantGenusZeroJFunction B' 1 bulk odd cor' d m (-i).toNat else 0)
      C (hinf' d m) hbar
  exact hfmem
end HodgeAtoms
