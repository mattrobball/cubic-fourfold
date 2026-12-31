module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».geometry.ample_invertible_sheaf
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_j_function
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lifted_torus_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.equivariant_big_j_point
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_j_function.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ.api
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_action_coordinates
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.lambda_power
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.integral_degree
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.point_polynomial
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.independent
import HodgeAtoms.Nodes.change.geometricBorelDescendantCorrelator
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.class_zero_symmetry
import HodgeAtoms.Nodes.change.geometric_borel_cor_zero_unit_pairing
import HodgeAtoms.Nodes.change.geometric_borel_cor_zero_singleton_eq_zero
import HodgeAtoms.Nodes.change.geometric_borel_cor_string_d_zero_nil
import HodgeAtoms.Nodes.change.geometric_borel_zero_below_top
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.correlator_slot
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.stage_supercomm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.ample_energy_nonneg_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.masterJ_isBigJPoint.stage_api.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.masterJ_isBigJPoint.big_j_stage_algebra
import Mathlib.LinearAlgebra.Dual.Basis

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.QRR
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option linter.style.haveILetI false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Multiplying the master equivariant J-function by `z` gives an equivariant big J point once the
geometric Borel correlators on the master blowup satisfy the genus-zero string equations in the
stable range (`d ≠ 0` at descendant level `0`, and `¬ (d = 0 ∧ w.length ≤ 1)` at positive
descendant levels). -/
@[blueprint "HodgeAtoms.masterJ_isBigJPoint_of_string"]
theorem masterJ_isBigJPoint_of_string
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let W := masterEquivariantTarget X I
    letI : ModObj (T).X W.over := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W.over) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W.over) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W.over) := complexPoint_continuousSMul W.over
    letI : ModObj (T').X W.over := liftedTorusModObj W.over
    let H := BorelCohomologyRing (ComplexPoint W.over) ℂ
    letI : Module (Polynomial ℂ) H :=
      Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
    ∀ (A : InvertibleSheaf W.over.left), IsAmple W.over.left A →
    ∀ {N : ℕ} (frame : MasterEquivariantFrame X I g N) (pos : Fin N ×ₗ ℕ → ℕ),
      (∀ n, {a | pos a ≤ n}.Finite) →
    ∀ Jfam : effectiveNumericalCurveClasses W.over.hom → ((Fin N ×ₗ ℕ) →₀ ℕ) →
        LocalizedBorelLoopCohomology (ComplexPoint W.over) ℂ,
      MasterEquivariantJFunction X I g frame Jfam →
      (∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
        (cor : effectiveNumericalCurveClasses W.structureMap → ℕ → List H →
          Module.Dual (Polynomial ℂ) H),
        GeometricBorelFundamentalSolutionInputs W B cor →
        (∀ (d : effectiveNumericalCurveClasses W.structureMap) (w : List H),
          d ≠ 0 → cor d 0 ((1 : H) :: w) = 0) ∧
        (∀ (d : effectiveNumericalCurveClasses W.structureMap) (k₀ : ℕ) (w : List H),
          ¬ (d = 0 ∧ w.length ≤ 1) → cor d (k₀ + 1) ((1 : H) :: w) = cor d k₀ w)) →
      let degx : Fin N ×ₗ ℕ → ℤ := fun a =>
        2 - (frame.degree (ofLex a).1 : ℤ) - 2 * ((ofLex a).2 : ℤ)
      let fam := fun d m => localizedZ (ComplexPoint W.over) * Jfam d m
      IsEquivariantBigJPoint W A degx pos fam := by
  classical
  dsimp only
  intro A hA N frame pos hpos Jfam hJ hstr
  let W := masterEquivariantTarget X I
  letI : ModObj (T).X W.over := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W.over) := complexPoint_continuousSMul W.over
  -- Transport along liftedTorusModObj W.over = masterTargetModObj g
  have hmain : ∀ (mMod : ModObj (T').X W.over), mMod = masterTargetModObj g →
      letI : ModObj (T').X W.over := mMod
      let H := BorelCohomologyRing (ComplexPoint W.over) ℂ
      letI : Module (Polynomial ℂ) H :=
        Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
      (∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
        (cor : effectiveNumericalCurveClasses W.structureMap → ℕ → List H →
          Module.Dual (Polynomial ℂ) H),
        GeometricBorelFundamentalSolutionInputs W B cor →
        (∀ (d : effectiveNumericalCurveClasses W.structureMap) (w : List H),
          d ≠ 0 → cor d 0 ((1 : H) :: w) = 0) ∧
        (∀ (d : effectiveNumericalCurveClasses W.structureMap) (k₀ : ℕ) (w : List H),
          ¬ (d = 0 ∧ w.length ≤ 1) → cor d (k₀ + 1) ((1 : H) :: w) = cor d k₀ w)) →
      IsEquivariantBigJPoint W A
        (fun a : Fin N ×ₗ ℕ => 2 - (frame.degree (ofLex a).1 : ℤ) - 2 * ((ofLex a).2 : ℤ))
        pos (fun d m => localizedZ (ComplexPoint W.over) * Jfam d m) := by
    intro mMod hmMod
    dsimp only
    intro hstr'
    subst hmMod
    letI : ModObj (T').X W.over := masterTargetModObj g
    let H := BorelCohomologyRing (ComplexPoint W.over) ℂ
    letI : Module (Polynomial ℂ) H :=
      Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
    let b : Module.Basis (Fin N) (Polynomial ℂ) H := frame.basis
    let deg : Fin N → ℕ := frame.degree
    let odd : Fin N ×ₗ ℕ → Bool := fun a => decide (deg (ofLex a).1 % 2 = 1)
    let bulk : Fin N ×ₗ ℕ → H := fun a => ((Polynomial.X : Polynomial ℂ) ^ (ofLex a).2) • b (ofLex a).1
    let degx : Fin N ×ₗ ℕ → ℤ := fun a => 2 - (deg (ofLex a).1 : ℤ) - 2 * ((ofLex a).2 : ℤ)
    -- 1. Extract B, cor, GeometricBorelFundamentalSolutionInputs, and BorelLoopExpansionAtInfinity
    have hJ' : ∃ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
        (cor : effectiveNumericalCurveClasses W.structureMap → ℕ → List H →
          Module.Dual (Polynomial ℂ) H),
        GeometricBorelFundamentalSolutionInputs W B cor ∧
        ∀ d m, BorelLoopExpansionAtInfinity (ComplexPoint W.over) ℂ (Jfam d m) (fun i : ℤ =>
          if i ≤ 0 then equivariantGenusZeroJFunction B 1 bulk odd cor d m (-i).toNat else 0) := by
      rw [masterEquivariantJFunction_def] at hJ
      exact hJ
    obtain ⟨B, cor, hgeo, hexp⟩ := hJ'
    obtain ⟨hstr_pos0, hstr_succ⟩ := hstr' B cor hgeo
    -- 2. Unconditional injectivity of aeval (borelLambda PUnit ℂ)
    have inj : Function.Injective (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ)) := by
      intro p q hpq
      by_contra hne
      have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
      obtain ⟨r, hr⟩ : ∃ r, (p - q).coeff r ≠ 0 := by
        by_contra hall; push Not at hall
        exact hsub (by ext r; exact (hall r).trans (Polynomial.coeff_zero r).symm)
      have hcomp := aeval_borelLambda_punit_component_ne_zero (p - q) r hr
      have h0 : Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ) (p - q) = 0 := by
        rw [map_sub, hpq, sub_self]
      rw [h0] at hcomp
      exact hcomp rfl
    -- 3. Build right dual basis bd with B (b j) (bd i) = if i = j then 1 else 0
    haveI : Module.Free (Polynomial ℂ) H := Module.Free.of_basis b
    haveI : Module.Finite (Polynomial ℂ) H := Module.Finite.of_basis b
    let b' : Module.Basis (Fin N) (Polynomial ℂ) (Module.Dual (Polynomial ℂ) H) := b.map B
    let bd : Fin N → H := fun i => (Module.evalEquiv (Polynomial ℂ) H).symm (b'.dualBasis i)
    have hdual : ∀ i j, B (b j) (bd i) = if i = j then 1 else 0 := by
      intro i j
      dsimp only [bd]
      rw [Module.apply_evalEquiv_symm_apply (Polynomial ℂ) H (B (b j)) (b'.dualBasis i)]
      change b'.dualBasis i (b' j) = _
      rw [Module.Basis.dualBasis_apply_self]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    -- 4. Build geometric basis correlators corr for ALL m, d, i, k
    have hex_corr : ∀ (m : ℕ) (d : effectiveNumericalCurveClasses W.structureMap)
        (idx : Fin m → Fin N) (k : Fin m → ℕ),
        ∃ p : Polynomial ℂ,
          IsGeometricBorelDescendantValue W m d (fun l => b (idx l)) k p := by
      intro m d idx k
      obtain ⟨st, mk, c⟩ := exists_compatible_geometricBorelStages W
        (masterTarget_action_coordinates g) m d (fun l => b (idx l)) k
      obtain ⟨p, hp⟩ := borelPoint_aeval_surjective
        (geometricBorelDescendantIntegral W m d (fun l => b (idx l)) k st mk c)
      exact ⟨p, ⟨st, mk, c, hp⟩, fun st' mk' c' =>
        hp.trans (geometricBorelDescendantIntegral_independent W m d (fun l => b (idx l)) k
          st st' mk mk' c c')⟩
    let corr : ∀ m : ℕ, effectiveNumericalCurveClasses W.structureMap →
        (Fin m → Fin N) → (Fin m → ℕ) → Polynomial ℂ :=
      fun m d idx k => Classical.choose (hex_corr m d idx k)
    have hcorr : ∀ (m : ℕ) (d : effectiveNumericalCurveClasses W.structureMap)
        (idx : Fin m → Fin N) (k : Fin m → ℕ),
        IsGeometricBorelDescendantValue W m d (fun l => b (idx l)) k (corr m d idx k) :=
      fun m d idx k => Classical.choose_spec (hex_corr m d idx k)
    -- 5. Parity selection rule from integral_coeff_eq
    have heven_novCurve : ∀ d : effectiveNumericalCurveClasses W.structureMap,
        Even (novikovCurveDegree W d) := by
      intro d
      haveI hS : SmoothOfRelativeDimension (TopologicalSpace.dim W.over.left) W.structureMap :=
        inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim W.over.left) W.over.hom)
      have hnov : novikovCurveDegree W d = 2 * (letI : IsProper (W.over.left ↘ Spec (.of ℂ)) :=
            inferInstanceAs (IsProper W.structureMap)
          letI : SmoothOfRelativeDimension (TopologicalSpace.dim W.over.left)
              (W.over.left ↘ Spec (.of ℂ)) := hS
          numericalTangentFirstChernDegree (k := ℂ) (X := W.over.left)
            (TopologicalSpace.dim W.over.left) d) := by
        letI : IsProper (W.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper W.structureMap)
        letI : SmoothOfRelativeDimension (TopologicalSpace.dim W.over.left)
          (W.over.left ↘ Spec (.of ℂ)) := hS
        exact actualNovikovGrading_eq_two_mul_numericalTangentFirstChernDegree W.over
          (TopologicalSpace.dim W.over.left) d
      rw [hnov]
      exact even_two_mul _
    have hparity_gen : ∀ {n : ℕ} (d : effectiveNumericalCurveClasses W.structureMap)
        (ins : Fin n → H) (e : Fin n → ℕ) (ψ : Fin n → ℕ) (p : Polynomial ℂ),
        IsGeometricBorelDescendantValue W n d ins ψ p →
        (∀ l q, (ins l) q ≠ 0 → q = e l) →
        p ≠ 0 → Even (∑ l : Fin n, (e l : ℤ)) := by
      intro n d ins e ψ p hval hins hpne
      obtain ⟨r, hr⟩ : ∃ r, p.coeff r ≠ 0 := by
        by_contra hall; push Not at hall
        exact hpne (by ext r; exact (hall r).trans (Polynomial.coeff_zero r).symm)
      have heq := integral_coeff_eq W n d ins e ψ p hval hins r hr
      obtain ⟨knov, hknov⟩ := heven_novCurve d
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hknov] at heq
      refine ⟨(r : ℤ) - (∑ l : Fin n, (ψ l : ℤ)) + (TopologicalSpace.dim W.over.left : ℤ) +
        knov + (n : ℤ) - 3, ?_⟩
      linarith
    have hone_deg0 : ∀ q : ℕ, (1 : H) q ≠ 0 → q = 0 := by
      intro q hq
      by_contra hne
      apply hq
      change (DirectSum.of (fun k : ℕ =>
          ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W.over) k)) 0 _) q = 0
      exact DirectSum.of_eq_of_ne 0 q _ hne
    -- 6. Super-symmetry of B: B (b i) x = (-1)^(deg i) * B x (b i)
    have hsymm : ∀ (i : Fin N) (x : H),
        B (b i) x = ((-1 : Polynomial ℂ) ^ (deg i)) * B x (b i) := by
      have hsymm_basis : ∀ i j : Fin N,
          B (b i) (b j) = ((-1 : Polynomial ℂ) ^ (deg i)) * B (b j) (b i) := by
        intro i j
        have hB_eq_cor : ∀ u v : H, B u v = cor 0 0 [u, v] 1 := by
          intro u v
          have h1 := hgeo.1 u v
          have h2 := hgeo.2 0 0 [u, v] 1
          have hget : ([u, v] ++ [(1 : H)]).get = ![u, v, (1 : H)] := by
            funext l; fin_cases l <;> rfl
          dsimp only at h2
          simp only [hget, ite_self] at h2
          exact geometricBorelDescendantValue_unique W inj 3 0 ![u, v, 1] (fun _ => 0) _ _ h1 h2
        have hsym := geometricBorelCorrelator_symmetry_class_zero W inj B cor hgeo 0 []
          (b i) (b j) [] (deg i) (deg j) (frame.homogeneous i) (frame.homogeneous j)
        have hsym1 := LinearMap.congr_fun hsym (1 : H)
        simp only [List.nil_append, LinearMap.smul_apply, smul_eq_mul] at hsym1
        rw [hB_eq_cor (b i) (b j), hB_eq_cor (b j) (b i), hsym1]
        by_cases hpar : Odd (deg i) ↔ Odd (deg j)
        · congr 1
          by_cases hi : Odd (deg i)
          · have hj : Odd (deg j) := hpar.mp hi
            rw [ite_eq_left ⟨hi, hj⟩, pow_one, Odd.neg_one_pow hi]
          · have hj : ¬ Odd (deg j) := fun h => hi (hpar.mpr h)
            rw [ite_eq_right (fun h => hi h.1), pow_zero,
              Even.neg_one_pow (Nat.not_odd_iff_even.mp hi)]
        · -- Opposite parity: both B (b i) (b j) and B (b j) (b i) vanish by hparity_gen
          have hBji0 : B (b j) (b i) = 0 := by
            by_contra hne
            have hev := hparity_gen 0 ![b j, b i, 1] ![deg j, deg i, 0] (fun _ => 0)
              (B (b j) (b i)) (hgeo.1 (b j) (b i)) (by
                intro l q hq
                fin_cases l
                · by_contra hc; exact hq (frame.homogeneous j q hc)
                · by_contra hc; exact hq (frame.homogeneous i q hc)
                · exact hone_deg0 q hq) hne
            change Even ((deg j : ℤ) + (deg i : ℤ) + 0) at hev
            have hev_nat : Even (deg j + deg i) := by
              obtain ⟨k, hk⟩ := hev
              exact ⟨k.toNat, by omega⟩
            rcases Nat.even_or_odd (deg i) with hi | hi <;>
              rcases Nat.even_or_odd (deg j) with hj | hj
            · exact hpar ⟨fun h => False.elim ((Nat.not_odd_iff_even.mpr hi) h),
                fun h => False.elim ((Nat.not_odd_iff_even.mpr hj) h)⟩
            · obtain ⟨a, ha⟩ := hi; obtain ⟨c, hc⟩ := hj; obtain ⟨m, hm⟩ := hev_nat; omega
            · obtain ⟨a, ha⟩ := hi; obtain ⟨c, hc⟩ := hj; obtain ⟨m, hm⟩ := hev_nat; omega
            · exact hpar ⟨fun _ => hj, fun _ => hi⟩
          rw [← hB_eq_cor (b j) (b i), hBji0, mul_zero, mul_zero]
      intro i x
      have hBsum : B (∑ j : Fin N, b.repr x j • b j) = ∑ j : Fin N, b.repr x j • B (b j) := by
        change B.toLinearMap (∑ j : Fin N, b.repr x j • b j) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => map_smul B.toLinearMap _ _
      rw [← b.sum_repr x, map_sum, hBsum, LinearMap.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hsymm_basis i j]
      ring
    -- 7. Multilinearity & uniqueness matching cor and corr on words
    have hmatch : ∀ (d : effectiveNumericalCurveClasses W.structureMap) (k₀ : ℕ)
        (word : List (Fin N ×ₗ ℕ)) (i : Fin N),
        cor d k₀ (word.map bulk) (b i) =
          (Polynomial.X ^ (word.map (fun a => (ofLex a).2)).sum) *
            corr (word.length + 1) d
              (Fin.snoc (fun j : Fin word.length => (ofLex (word.get j)).1) i)
              (Fin.snoc (fun _ : Fin word.length => 0) k₀) := by
      intro d k₀ word i
      let r := word.length
      let ψ : Fin (r + 1) → ℕ := Fin.snoc (fun _ : Fin r => 0) k₀
      let vBase : Fin (r + 1) → H :=
        Fin.snoc (fun j : Fin r => b (ofLex (word.get j)).1) (b i)
      have hscale : ∀ (s : ℕ) (hs : s ≤ r),
          let vS : Fin (r + 1) → H := fun l =>
            if h : l.val < s then
              ((Polynomial.X : Polynomial ℂ) ^ (ofLex (word.get ⟨l.val, by omega⟩)).2) • vBase l
            else vBase l
          let expS : ℕ := ((word.take s).map (fun a => (ofLex a).2)).sum
          IsGeometricBorelDescendantValue W (r + 1) d vS ψ
            ((Polynomial.X : Polynomial ℂ) ^ expS *
              corr (r + 1) d (Fin.snoc (fun j : Fin r => (ofLex (word.get j)).1) i) ψ) := by
        intro s
        induction s with
        | zero =>
          intro _
          dsimp only
          simp only [Nat.not_lt_zero, dite_false, List.take_zero, List.map_nil, List.sum_nil,
            pow_zero, one_mul]
          have hv : vBase = fun l =>
              b (Fin.snoc (α := fun _ => Fin N) (fun j : Fin r => (ofLex (word.get j)).1) i l) := by
            funext l
            exact Fin.lastCases (by simp [vBase]) (fun j => by simp [vBase]) l
          rw [hv]
          exact hcorr (r + 1) d _ ψ
        | succ s ih =>
          intro hs
          have hprev := ih (Nat.le_of_succ_le hs)
          let idxS : Fin (r + 1) := ⟨s, by omega⟩
          let sc : Polynomial ℂ := (Polynomial.X : Polynomial ℂ) ^ (ofLex (word.get ⟨s, hs⟩)).2
          have hsm := geometricBorelDescendantValue_smul W (r + 1) d _ ψ idxS sc _ hprev
          have hv_upd : Function.update
              (fun l : Fin (r + 1) =>
                if h : l.val < s then
                  ((Polynomial.X : Polynomial ℂ) ^ (ofLex (word.get ⟨l.val, by omega⟩)).2) • vBase l
                else vBase l)
              idxS
              (sc • (if h : idxS.val < s then
                ((Polynomial.X : Polynomial ℂ) ^ (ofLex (word.get ⟨idxS.val, by omega⟩)).2) • vBase idxS
              else vBase idxS)) =
              fun l : Fin (r + 1) =>
                if h : l.val < s + 1 then
                  ((Polynomial.X : Polynomial ℂ) ^ (ofLex (word.get ⟨l.val, by omega⟩)).2) • vBase l
                else vBase l := by
            funext l
            by_cases hl : l = idxS
            · subst hl
              rw [Function.update_self]
              have hnotlt : ¬ idxS.val < s := by simp [idxS]
              have hlt : idxS.val < s + 1 := by simp [idxS]
              rw [dite_eq_right hnotlt, dite_eq_left hlt]
            · rw [Function.update_of_ne hl]
              have hne : l.val ≠ s := fun h => hl (Fin.ext h)
              by_cases hlt : l.val < s
              · rw [dite_eq_left hlt, dite_eq_left (Nat.lt_succ_of_lt hlt)]
              · rw [dite_eq_right hlt, dite_eq_right (by omega)]
          have hexp_succ : ((word.take (s + 1)).map (fun a => (ofLex a).2)).sum =
              ((word.take s).map (fun a => (ofLex a).2)).sum + (ofLex (word.get ⟨s, hs⟩)).2 := by
            rw [List.take_succ_eq_append_getElem hs, List.map_append, List.sum_append,
              List.map_singleton, List.sum_singleton]
            rfl
          have hpoly : sc * ((Polynomial.X : Polynomial ℂ) ^
                ((word.take s).map (fun a => (ofLex a).2)).sum *
                corr (r + 1) d (Fin.snoc (fun j : Fin r => (ofLex (word.get j)).1) i) ψ) =
              (Polynomial.X : Polynomial ℂ) ^
                ((word.take (s + 1)).map (fun a => (ofLex a).2)).sum *
                corr (r + 1) d (Fin.snoc (fun j : Fin r => (ofLex (word.get j)).1) i) ψ := by
            rw [hexp_succ, pow_add]
            dsimp only [sc]
            ring
          rw [hv_upd, hpoly] at hsm
          exact hsm
      have hfull := hscale r le_rfl
      dsimp only at hfull
      rw [List.take_of_length_le le_rfl] at hfull
      have hlen_eq : (word.map bulk ++ [b i]).length = r + 1 := by simp [r]
      have hgeo_cast := IsGeometricBorelDescendantValue.cast_fin W hlen_eq d
        (word.map bulk ++ [b i]).get
        (fun l => if l.val = (word.map bulk).length then k₀ else 0)
        (cor d k₀ (word.map bulk) (b i))
        (hgeo.2 d k₀ (word.map bulk) (b i))
      have hv_eq : (fun l : Fin (r + 1) =>
          (word.map bulk ++ [b i]).get (Fin.cast hlen_eq.symm l)) =
          (fun l : Fin (r + 1) =>
            if h : l.val < r then
              ((Polynomial.X : Polynomial ℂ) ^ (ofLex (word.get ⟨l.val, by omega⟩)).2) • vBase l
            else vBase l) := by
        funext l
        refine Fin.lastCases ?_ (fun j => ?_) l
        · have hnotlt : ¬ (Fin.last r).val < r := by simp
          rw [dite_eq_right hnotlt]
          simp only [vBase, Fin.snoc_last, List.get_eq_getElem, Fin.val_cast, Fin.val_last]
          rw [List.getElem_append_right (by simp [r])]
          simp [r]
        · have hlt : (j.castSucc : Fin (r + 1)).val < r := j.isLt
          rw [dite_eq_left hlt]
          simp only [vBase, Fin.snoc_castSucc, List.get_eq_getElem, Fin.val_cast, Fin.val_castSucc]
          rw [List.getElem_append_left (by simp [r, j.isLt]), List.getElem_map]
      have hpsi_eq : (fun l : Fin (r + 1) =>
          if (Fin.cast hlen_eq.symm l).val = (word.map bulk).length then k₀ else 0) = ψ := by
        funext l
        refine Fin.lastCases ?_ (fun j => ?_) l
        · simp [ψ, r]
        · simp [ψ, r, j.isLt.ne]
      rw [hv_eq, hpsi_eq] at hgeo_cast
      exact geometricBorelDescendantValue_unique W inj (r + 1) d _ ψ _ _ hgeo_cast hfull
    -- 8. Parity selection for corr
    have hparity : ∀ (r : ℕ) (d : effectiveNumericalCurveClasses W.structureMap)
        (idx : Fin r → Fin N) (i : Fin N) (k₀ : ℕ),
        corr (r + 1) d (Fin.snoc (α := fun _ => Fin N) idx i)
          (Fin.snoc (α := fun _ => ℕ) (fun _ : Fin r => 0) k₀) ≠ 0 →
          Even ((∑ j : Fin r, (deg (idx j) : ℤ)) + (deg i : ℤ)) := by
      intro r d idx i k₀ hne
      let idx' : Fin (r + 1) → Fin N := Fin.snoc (α := fun _ => Fin N) idx i
      let ψ' : Fin (r + 1) → ℕ := Fin.snoc (α := fun _ => ℕ) (fun _ : Fin r => 0) k₀
      have hev := hparity_gen d (fun l => b (idx' l))
        (fun l => deg (idx' l)) ψ' (corr (r + 1) d idx' ψ')
        (hcorr (r + 1) d idx' ψ') (by
          intro l q hq
          by_contra hc
          exact hq (frame.homogeneous (idx' l) q hc)) hne
      rw [Fin.sum_univ_castSucc] at hev
      simpa only [idx', Fin.snoc_castSucc, Fin.snoc_last] using hev
    -- 9. Degree-zero string pieces from existing lemmas on main
    have hstr0_one : ∀ x : H, cor 0 0 [1, x] = B x :=
      geometricBorel_cor_zero_unit_pairing W inj B cor hgeo
    have hstr_succ_zero : ∀ (k₀ : ℕ) (x : H), cor 0 (k₀ + 1) [1, x] = 0 := by
      intro k₀ x
      rw [geometricBorel_cor_string_d_zero_nil W B cor hgeo k₀ x,
        geometricBorel_cor_zero_singleton_eq_zero W B cor hgeo k₀ x]
    have hstr0_zero : ∀ (d : effectiveNumericalCurveClasses W.structureMap) (w : List H),
        ¬ (d = 0 ∧ w.length = 1) → cor d 0 ((1 : H) :: w) = 0 := by
      intro d w hdw
      by_cases hd0 : d = 0
      · subst hd0
        have hwne1 : w.length ≠ 1 := fun h => hdw ⟨rfl, h⟩
        rcases w with _ | ⟨x, _ | ⟨y, rest⟩⟩
        · exact geometricBorel_cor_zero_singleton_eq_zero W B cor hgeo 0 1
        · exact absurd rfl hwne1
        · obtain ⟨N', b0, deg0, ⟨one0, hone0⟩, hdeg0⟩ :=
            (geometricBorelFundamentalSolutionRealization W (masterTarget_action_coordinates g)).1
          exact geometricBorel_zero_below_top W b0 one0 deg0 hone0 hdeg0 B cor hgeo 0
            ((1 : H) :: x :: y :: rest) (by simp)
      · exact hstr_pos0 d w hd0
    -- 10. Assemble IsEquivariantBigJPoint
    rw [isEquivariantBigJPoint_iff]
    refine ⟨N, b, deg, bd, corr,
      fun d m i => if i - 1 ≤ 0 then equivariantGenusZeroJFunction B 1 bulk odd cor d m (-(i - 1)).toNat else 0,
      frame.homogeneous,
      fun i j => by rw [← hdual i j]; exact hgeo.1 (b j) (bd i),
      fun m d _ idx k => hcorr m d idx k,
      fun d m => ?_,
      ?_⟩
    · have hz := borelLoopExpansionAtInfinity_z_mul (ComplexPoint W.over) ℂ (hexp d m)
      rw [← localizedZ_def (ComplexPoint W.over)] at hz
      exact hz
    · have hω_fin : ∀ n : ℕ, {d : effectiveNumericalCurveClasses W.over.hom |
          energyOnEffectiveNumericalClasses W.over.hom A d < (n : ℝ)}.Finite :=
        fun n => (ampleEnergy_nonneg_and_finite W.over.hom A hA).2 (n : ℝ)
      exact isBigJStageFamily_of_genusZeroJ
        (novikovDegree W) (even_novikovDegree W)
        (energyOnEffectiveNumericalClasses W.over.hom A)
        (map_zero _) hω_fin deg pos hpos b bd 1 B cor corr
        hdual hsymm hmatch hparity hstr0_one hstr0_zero hstr_succ_zero hstr_succ
  exact hmain (liftedTorusModObj W.over) (liftedTorusModObj_def W.over) hstr

end HodgeAtoms
