module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_solution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_ops
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.homogeneity
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.integral_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_solution_expansion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_solution.api

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "P" => MvPolynomial Bool ℂ
local notation "A" => HomogeneousParameterLocalization ℂ

variable (W : SmoothProjectiveComplexVariety)
    [ModObj (T₁).X W.over] [MulAction ℂˣ (ComplexPoint W.over)]
    [ContinuousSMul ℂˣ (ComplexPoint W.over)]

/-- The ordered solution of a homogeneous class with homogeneous letters is homogeneous in the
localized loop cohomology, of the parity of the sum of the degrees. -/
@[blueprint "HodgeAtoms.borelWordSolution_mem_degree"]
theorem borelWordSolution_mem_degree (action : IsRankOneTorusAction W) :
    let H := BorelCohomologyRing (ComplexPoint W.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H
      (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
    ∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (cor : effectiveNumericalCurveClasses W.structureMap → ℕ → List H →
        Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs W B cor →
      ∀ {J : Type} (cls : J → H) (deg : J → ℕ), (∀ j q, q ≠ deg j → cls j q = 0) →
      ∀ (a : H) (na : ℕ), (∀ q, q ≠ na → a q = 0) →
      ∀ (q : effectiveNumericalCurveClasses W.structureMap) (w : List J),
        ∃ n : ℤ, (Even n ↔ Even (na + (w.map deg).sum)) ∧
          borelWordSolution W B cor q (w.map cls) a ∈
            localizedBorelLoopDegree (ComplexPoint W.over) ℂ n := by
  intro H B cor hinputs J cls deg hcls a na ha q w
  letI : Module (Polynomial ℂ) H := Module.compHom H
    (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
  classical
  have hsum_cast : ∀ u : List J,
      (u.map fun j => (deg j : ℤ)).sum = ((u.map deg).sum : ℤ) := by
    intro u
    induction u with
    | nil => simp
    | cons j u ih => simp only [List.map_cons, List.sum_cons, ih, Nat.cast_add]
  have exists_get_degrees : ∀ {α : Type} {Q : α → ℕ → Prop} {L : List α} {N : List ℕ},
      List.Forall₂ Q L N → ∃ e : Fin L.length → ℕ, (∀ i, Q (L.get i) (e i)) ∧
        ∑ i, (e i : ℤ) = (N.map fun n : ℕ => (n : ℤ)).sum := by
    intro α Q L N h
    induction h with
    | nil => exact ⟨fun i => i.elim0, fun i => i.elim0, rfl⟩
    | @cons x n L N hx _ ih =>
      obtain ⟨e, he, hs⟩ := ih
      refine ⟨Fin.cons n e, fun i => Fin.cases hx he i, ?_⟩
      rw [List.map_cons, List.sum_cons, ← hs]
      exact Fin.sum_univ_succ (fun i : Fin (L.length + 1) => ((Fin.cons n e : _ → ℕ) i : ℤ))
  have forall₂_cons_map_append : ∀ {α I : Type} {Q : α → ℕ → Prop} {f : I → α} {g : I → ℕ}
      {a b : α} {n t : ℕ}, Q a n → (∀ i, Q (f i) (g i)) → Q b t → ∀ u : List I,
      List.Forall₂ Q ((a :: u.map f) ++ [b]) ((n :: u.map g) ++ [t]) := by
    intro α I Q f g a b n t ha hf hb u
    refine List.Forall₂.cons ha ?_
    induction u with
    | nil => exact List.Forall₂.cons hb List.Forall₂.nil
    | cons i u ih => exact List.Forall₂.cons (hf i) ih
  have sum_two_mul_ite : ∀ {N K c : ℕ}, K < N →
      (∑ i : Fin N, 2 * ((if i.val = K then c else 0 : ℕ) : ℤ)) = 2 * (c : ℤ) := by
    intro N K c hK
    rw [Finset.sum_eq_single (⟨K, hK⟩ : Fin N)
      (fun i _ hi => by rw [if_neg fun h' => hi (Fin.ext h')]; rfl)
      (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl]
  have hnov_even : Even (novikovCurveDegree W q) :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.actualNovikovGrading_even
      W.over (TopologicalSpace.dim W.over.left) q
  obtain ⟨uNov, huNov⟩ := hnov_even
  have hcoeff := borelWordCoefficient_apply W B cor q (w.map cls) a
  refine ⟨(na : ℤ) + ((w.map deg).sum : ℤ) - novikovCurveDegree W q -
      2 * (w.length : ℤ), ?_, ?_⟩
  · constructor
    · rintro ⟨r, hr⟩
      have ht : (((r + uNov + (w.length : ℤ)).toNat : ℕ) : ℤ) =
          r + uNov + (w.length : ℤ) := by
        apply Int.toNat_of_nonneg
        have hnn : (0 : ℤ) ≤ (na : ℤ) + ((w.map deg).sum : ℤ) := by positivity
        omega
      refine ⟨(r + uNov + (w.length : ℤ)).toNat, ?_⟩
      omega
    · rintro ⟨m, hm⟩
      refine ⟨(m : ℤ) - uNov - (w.length : ℤ), ?_⟩
      have hm' : ((na + (w.map deg).sum : ℕ) : ℤ) = (m : ℤ) + (m : ℤ) := by
        exact_mod_cast hm
      push_cast at hm'
      omega
  · apply localizedBorelLoopDegree_of_expansionAtInfinity
    · exact borelWordSolution_expansion W action B cor hinputs q (w.map cls) a
    · intro i k hk
      rw [hcoeff i] at hk
      rcases lt_trichotomy i 0 with hi | hi | hi
      · by_cases h0 : q = 0 ∧ w.map cls = []
        · rw [if_neg (ne_of_lt hi), if_neg (fun h => h.2 h0)] at hk
          exact absurd rfl hk
        · rw [if_neg (ne_of_lt hi), if_pos ⟨hi, h0⟩] at hk
          set kk' := (-i).toNat - 1 with hkk'
          set x := B.symm (cor q kk' (a :: w.map cls)) with hx_def
          set yc := DirectSum.of (fun t => borelCohomology (ModuleCat.of ℂ ℂ)
            (ComplexPoint W.over) t) k (x k) with hyc_def
          have hy_ne : yc ≠ 0 := by
            intro h0z
            apply hk
            have h1 := congrArg (fun z : BorelCohomologyRing (ComplexPoint W.over) ℂ => z k) h0z
            simp only [hyc_def, DirectSum.of_eq_same] at h1
            exact h1
          have hBy_ne : B yc ≠ 0 :=
            fun h0z => hy_ne ((map_eq_zero_iff B B.injective).mp h0z)
          obtain ⟨b0, hb0⟩ : ∃ b0, B yc b0 ≠ 0 := by
            by_contra hcon
            push_neg at hcon
            exact hBy_ne (LinearMap.ext hcon)
          have hb0sum : b0 = ∑ t ∈ b0.support,
              DirectSum.of (fun s => borelCohomology (ModuleCat.of ℂ ℂ)
                (ComplexPoint W.over) s) t (b0 t) := (DirectSum.sum_support_of b0).symm
          obtain ⟨t, htne⟩ : ∃ t, B yc
              (DirectSum.of (fun s => borelCohomology (ModuleCat.of ℂ ℂ)
                (ComplexPoint W.over) s) t (b0 t)) ≠ 0 := by
            by_contra hcon
            push_neg at hcon
            apply hb0
            rw [hb0sum, map_sum]
            exact Finset.sum_eq_zero (fun t _ => hcon t)
          set bt := DirectSum.of (fun s => borelCohomology (ModuleCat.of ℂ ℂ)
            (ComplexPoint W.over) s) t (b0 t) with hbt_def
          obtain ⟨r, hr⟩ : ∃ r, (B yc bt).coeff r ≠ 0 := by
            by_contra hcon
            push_neg at hcon
            exact htne (Polynomial.ext hcon)
          have hyc_hom : ∀ s, yc s ≠ 0 → s = k := by
            intro s hs
            by_contra hne
            exact hs (by rw [hyc_def]; exact DirectSum.of_eq_of_ne _ _ _ hne)
          have hbt_hom : ∀ s, bt s ≠ 0 → s = t := by
            intro s hs
            by_contra hne
            exact hs (by rw [hbt_def]; exact DirectSum.of_eq_of_ne _ _ _ hne)
          have hone_hom : ∀ s, (1 : BorelCohomologyRing (ComplexPoint W.over) ℂ) s ≠ 0 →
              s = 0 := by
            intro s hs
            by_contra hne
            apply hs
            rw [DirectSum.one_def]
            exact DirectSum.of_eq_of_ne _ _ _ hne
          have hpair_ins : ∀ (j : Fin 3) s, (![yc, bt, 1] j) s ≠ 0 → s = ![k, t, 0] j := by
            intro j s hs
            fin_cases j
            · have h1 := hyc_hom s (by simpa using hs)
              simpa using h1
            · have h2 := hbt_hom s (by simpa using hs)
              simpa using h2
            · have h3 := hone_hom s (by simpa using hs)
              simpa using h3
          have hpair_r : 2 * (r : ℤ) = (k : ℤ) + (t : ℤ) -
              2 * (TopologicalSpace.dim W.over.left : ℤ) := by
            have h := integral_coeff_eq W 3 0 ![yc, bt, 1] ![k, t, 0] (fun _ => 0)
              (B yc bt) (hinputs.1 yc bt) hpair_ins r hr
            rw [Fin.sum_univ_three] at h
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.head_cons, Matrix.tail_cons, map_zero, Nat.cast_zero,
              Nat.cast_ofNat] at h
            linarith
          have hxsum : x = ∑ s ∈ x.support,
              DirectSum.of (fun u => borelCohomology (ModuleCat.of ℂ ℂ)
                (ComplexPoint W.over) u) s (x s) := (DirectSum.sum_support_of x).symm
          have hterm : ∀ s ≠ k, (B (DirectSum.of (fun u => borelCohomology
              (ModuleCat.of ℂ ℂ) (ComplexPoint W.over) u) s (x s)) bt).coeff r = 0 := by
            intro s hs
            by_contra hne
            set ys := DirectSum.of (fun u => borelCohomology (ModuleCat.of ℂ ℂ)
              (ComplexPoint W.over) u) s (x s) with hys_def
            have hys_hom : ∀ u, ys u ≠ 0 → u = s := by
              intro u hu
              by_contra hne2
              exact hu (by rw [hys_def]; exact DirectSum.of_eq_of_ne _ _ _ hne2)
            have hins : ∀ (j : Fin 3) u, (![ys, bt, 1] j) u ≠ 0 → u = ![s, t, 0] j := by
              intro j u hu
              fin_cases j
              · have h1 := hys_hom u (by simpa using hu)
                simpa using h1
              · have h2 := hbt_hom u (by simpa using hu)
                simpa using h2
              · have h3 := hone_hom u (by simpa using hu)
                simpa using h3
            have h := integral_coeff_eq W 3 0 ![ys, bt, 1] ![s, t, 0] (fun _ => 0)
              (B ys bt) (hinputs.1 ys bt) hins r hne
            rw [Fin.sum_univ_three] at h
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.head_cons, Matrix.tail_cons, map_zero, Nat.cast_zero,
              Nat.cast_ofNat] at h
            have h2 : 2 * (r : ℤ) = (s : ℤ) + (t : ℤ) -
                2 * (TopologicalSpace.dim W.over.left : ℤ) := by linarith
            omega
          have hsum_coeff : ((B x) bt).coeff r = (B yc bt).coeff r := by
            calc ((B x) bt).coeff r
                = ∑ s ∈ x.support, (B (DirectSum.of (fun u => borelCohomology
                    (ModuleCat.of ℂ ℂ) (ComplexPoint W.over) u) s (x s)) bt).coeff r := by
                  nth_rewrite 1 [hxsum]
                  rw [map_sum, LinearMap.sum_apply, ← Polynomial.lcoeff_apply, map_sum]
                  simp only [Polynomial.lcoeff_apply]
              _ = (B yc bt).coeff r := by
                  apply Finset.sum_eq_single k
                  · intro s _ hs
                    exact hterm s hs
                  · intro hnot
                    exact absurd (DFinsupp.mem_support_iff.mpr hk) hnot
          have hBx : B x = cor q kk' (a :: w.map cls) := by
            rw [hx_def]
            exact LinearEquiv.apply_symm_apply B _
          have hcor_r : (cor q kk' (a :: w.map cls) bt).coeff r ≠ 0 := by
            rw [← hBx, hsum_coeff]
            exact hr
          obtain ⟨e, he, hes⟩ := exists_get_degrees
            (Q := fun (z : BorelCohomologyRing (ComplexPoint W.over) ℂ) n =>
              ∀ s, z s ≠ 0 → s = n)
            (forall₂_cons_map_append
              (Q := fun (z : BorelCohomologyRing (ComplexPoint W.over) ℂ) n =>
                ∀ s, z s ≠ 0 → s = n) (f := cls) (g := deg)
              (fun s hs => by_contra fun h => hs (ha s h))
              (fun j s hs => by_contra fun h => hs (hcls j s h)) hbt_hom w)
          have hcor_eq := integral_coeff_eq W ((a :: w.map cls) ++ [bt]).length q
            ((a :: w.map cls) ++ [bt]).get e
            (fun j => if j.val = (a :: w.map cls).length then kk' else 0)
            (cor q kk' (a :: w.map cls) bt)
            (hinputs.2 q kk' (a :: w.map cls) bt) he r hcor_r
          rw [Finset.sum_add_distrib, hes,
            sum_two_mul_ite (show (a :: w.map cls).length <
              ((a :: w.map cls) ++ [bt]).length by simp)] at hcor_eq
          have hN : (((na :: w.map deg) ++ [t]).map fun n : ℕ => (n : ℤ)).sum =
              (na : ℤ) + ((w.map deg).sum : ℤ) + (t : ℤ) := by
            simp only [List.cons_append, List.map_cons, List.map_append, List.sum_cons,
              List.sum_append, List.map_nil, List.sum_nil, List.map_map, Function.comp_def]
            rw [hsum_cast w]
            ring
          rw [hN] at hcor_eq
          have hlen : ((a :: w.map cls) ++ [bt]).length = w.length + 2 := by simp
          have hlenZ : (((a :: w.map cls) ++ [bt]).length : ℤ) = (w.length : ℤ) + 2 := by
            rw [hlen]
            push_cast
            ring
          rw [hlenZ] at hcor_eq
          have hkk : (k : ℤ) = (na : ℤ) + ((w.map deg).sum : ℤ) +
              2 * ((kk' : ℕ) : ℤ) - novikovCurveDegree W q -
              2 * (w.length : ℤ) + 2 := by linarith
          have h1 : (((-i).toNat : ℕ) : ℤ) = -i :=
            Int.toNat_of_nonneg (by omega)
          have hcast : ((kk' : ℕ) : ℤ) = -i - 1 := by
            have hge : 1 ≤ (-i).toNat := by omega
            rw [hkk', Nat.cast_sub hge, h1]
            simp
          omega
      · subst hi
        rw [if_pos rfl] at hk
        by_cases h0 : q = 0 ∧ w.map cls = []
        · rw [if_pos h0] at hk
          have hkn : k = na := by_contra fun h => hk (ha k h)
          obtain ⟨hq0, hw0⟩ := h0
          have hwlen : w = [] := by
            cases w with
            | nil => rfl
            | cons j w => simp at hw0
          subst hwlen
          subst hq0
          rw [hkn]
          simp
        · rw [if_neg h0] at hk
          exact absurd rfl hk
      · rw [if_neg (ne_of_gt hi), if_neg (fun h => not_lt.mpr hi.le h.1)] at hk
        exact absurd rfl hk

end HodgeAtoms
