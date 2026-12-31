module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series
public import HodgeAtoms.Nodes.«def».iritani.master_blowup_ample_divisor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index

import HodgeAtoms.Nodes.«def».iritani.finite_slice_blowup_map.api
import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_slice_master_coordinate_degree
import TauCeti.LinearAlgebra.DirectSum.Basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.graded_basis_coordinate
import Hironaka.Manifold.Chart.Order

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators Classical DirectSum TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

namespace HodgeAtoms

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

private theorem auxSuperCoeffSum {J Γ : Type*} {par : Γ → ZMod 2} {R Q : Type*}
    [CommSemiring R] [Ring Q] [Algebra R Q] {σ : Q →ₐ[R] Q}
    (s : Finset J) (f : J → TauCeti.SuperMvPowerSeries par σ) (n : Γ →₀ ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  induction s using Finset.induction with
  | empty => simp [TauCeti.SuperMvPowerSeries.coeff_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        TauCeti.SuperMvPowerSeries.coeff_add, ih]

private theorem auxIdPowApply {R : Type*} [CommRing R] (e : ℕ) (x : R) :
    ((AlgHom.id R R) ^ e) x = x := by
  rw [AlgHom.coe_pow]
  induction e with
  | zero => rfl
  | succ e ih => rw [Function.iterate_succ_apply, AlgHom.id_apply, ih]

private theorem auxUnitsIntSmulCoeffNe (u : ℤˣ) (y : LaurentSeries ℂ) (k : ℤ) :
    (u • y).coeff k ≠ 0 ↔ y.coeff k ≠ 0 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp [Units.smul_def]

private theorem auxSuperListDecomp {K : Type*} [LinearOrder K] (parity : K → ZMod 2)
    (ws : List (TauCeti.SuperMvPowerSeries parity (AlgHom.id ℂ ℂ))) :
    ∀ {n : K →₀ ℕ}, TauCeti.OddSquarefree parity n → ws.prod.coeff n ≠ 0 →
      ∃ ns : Fin ws.length → (K →₀ ℕ), (∑ t, ns t) = n ∧
        ∀ t, (ws.get t).coeff (ns t) ≠ 0 := by
  induction ws with
  | nil =>
      intro n hn h
      simp only [List.prod_nil] at h
      rw [TauCeti.SuperMvPowerSeries.coeff_one] at h
      by_cases hn0 : n = 0
      · subst hn0
        exact ⟨fun _ => 0, by simp, fun t => (Nat.not_lt_zero _ t.isLt).elim⟩
      · rw [if_neg hn0] at h
        exact absurd h (by simp)
  | cons w ws ih =>
      intro n hn h
      rw [List.prod_cons, TauCeti.SuperMvPowerSeries.coeff_mul _ _ hn] at h
      obtain ⟨p, hp, hterm⟩ : ∃ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          (((-1 : ℤˣ) ^ TauCeti.koszulExponent parity p.1 p.2) •
            (w.coeff p.1 *
              ((AlgHom.id ℂ ℂ) ^ TauCeti.oddDegree parity p.1)
                (ws.prod.coeff p.2))) ≠ 0 := by
        by_contra hc
        push_neg at hc
        rw [Finset.sum_eq_zero hc] at h
        exact h rfl
      rw [auxIdPowApply] at hterm
      have hpadd : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp ((smul_ne_zero_iff_ne _).mp hterm)
      have hn2 : TauCeti.OddSquarefree parity p.2 := hn.mono (fun j => by
        have e := congrArg (fun f : K →₀ ℕ => f j) hpadd
        simp only [Finsupp.add_apply] at e
        omega)
      obtain ⟨ns, hns_sum, hns⟩ := ih hn2 hb
      refine ⟨Fin.cons p.1 ns, ?_, ?_⟩
      · simp only [List.length_cons, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        rw [hns_sum, hpadd]
      · intro t
        rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨t, rfl⟩
        · simpa using ha
        · simpa using hns t

private theorem auxNovikovListDecomp {K D : Type*} [LinearOrder K] [AddCommMonoid D]
    (parity : K → ZMod 2) (energy : D →+ ℝ)
    (ws : List (TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy)) :
    ∀ {β : D} {n : K →₀ ℕ} {k : ℤ}, TauCeti.OddSquarefree parity n →
      (((ws.prod).coeff β).coeff n).coeff k ≠ 0 →
      ∃ (βs : Fin ws.length → D) (ns : Fin ws.length → K →₀ ℕ) (ks : Fin ws.length → ℤ),
        (∑ t, βs t) = β ∧ (∑ t, ns t) = n ∧ (∑ t, ks t) = k ∧
        ∀ t, (((ws.get t).coeff (βs t)).coeff (ns t)).coeff (ks t) ≠ 0 := by
  induction ws with
  | nil =>
      intro β n k hn h
      classical
      simp only [List.prod_nil] at h
      rw [TauCeti.NovikovSeries.coeff_one] at h
      by_cases hβ : β = 0
      · subst hβ
        rw [if_pos rfl, TauCeti.SuperMvPowerSeries.coeff_one] at h
        by_cases hn0 : n = 0
        · subst hn0
          rw [if_pos rfl, HahnSeries.coeff_one] at h
          have hk0 : k = 0 := by
            by_contra hk
            rw [if_neg hk] at h
            exact h rfl
          subst hk0
          exact ⟨fun _ => 0, fun _ => 0, fun _ => 0, by simp, by simp, by simp,
            fun t => (Nat.not_lt_zero _ t.isLt).elim⟩
        · rw [if_neg hn0] at h
          simp at h
      · rw [if_neg hβ] at h
        simp at h
  | cons w ws ih =>
      intro β n k hn h
      classical
      simp only [List.prod_cons] at h
      rw [TauCeti.NovikovSeries.coeff_mul, auxSuperCoeffSum, HahnSeries.coeff_sum] at h
      obtain ⟨p, hp, hterm⟩ : ∃ p ∈
            (TauCeti.NovikovSeries.finite_setOf_add_eq w (ws.prod) β).toFinset,
          (((w.coeff p.1 * (ws.prod).coeff p.2).coeff n).coeff k) ≠ 0 := by
        by_contra hc
        push_neg at hc
        rw [Finset.sum_eq_zero hc] at h
        exact h rfl
      have hp' : p.1 + p.2 = β ∧ w.coeff p.1 ≠ 0 ∧ (ws.prod).coeff p.2 ≠ 0 := by
        have hpp := hp
        rw [Set.Finite.mem_toFinset] at hpp
        exact hpp
      obtain ⟨hpadd, -, -⟩ := hp'
      rw [TauCeti.SuperMvPowerSeries.coeff_mul _ _ hn, HahnSeries.coeff_sum] at hterm
      obtain ⟨q, hq, hterm⟩ : ∃ q ∈ Finset.HasAntidiagonal.antidiagonal n,
          (((-1 : ℤˣ) ^ TauCeti.koszulExponent parity q.1 q.2) •
            ((w.coeff p.1).coeff q.1 *
              ((AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) ^
                TauCeti.oddDegree parity q.1)
                (((ws.prod).coeff p.2).coeff q.2))).coeff k ≠ 0 := by
        by_contra hc
        push_neg at hc
        rw [Finset.sum_eq_zero hc] at hterm
        exact hterm rfl
      rw [auxIdPowApply] at hterm
      have hqadd : q.1 + q.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
      have hprod : ((w.coeff p.1).coeff q.1 *
          ((ws.prod).coeff p.2).coeff q.2).coeff k ≠ 0 :=
        (auxUnitsIntSmulCoeffNe _ _ _).mp hterm
      rw [HahnSeries.coeff_mul] at hprod
      obtain ⟨ij, hij, hijterm⟩ : ∃ ij ∈ Finset.antidiagonal
            ((w.coeff p.1).coeff q.1).isPWO_support
            (((ws.prod).coeff p.2).coeff q.2).isPWO_support k,
          ((w.coeff p.1).coeff q.1).coeff ij.1 *
            (((ws.prod).coeff p.2).coeff q.2).coeff ij.2 ≠ 0 := by
        by_contra hc
        push_neg at hc
        rw [Finset.sum_eq_zero hc] at hprod
        exact hprod rfl
      obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hijterm
      have hkadd : ij.1 + ij.2 = k := (Finset.mem_antidiagonal.mp hij).2.2
      have hn2 : TauCeti.OddSquarefree parity q.2 := hn.mono (fun t => by
        have e := congrArg (fun f : K →₀ ℕ => f t) hqadd
        simp only [Finsupp.add_apply] at e
        omega)
      obtain ⟨βs, ns, ks, hβs, hns, hks, hfac⟩ := ih hn2 hb
      refine ⟨Fin.cons p.1 βs, Fin.cons q.1 ns, Fin.cons ij.1 ks, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_cons, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        rw [hβs, hpadd]
      · simp only [List.length_cons, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        rw [hns, hqadd]
      · simp only [List.length_cons, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        rw [hks, hkadd]
      · intro t
        rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨t, rfl⟩
        · simpa using ha
        · simpa only [List.get_cons_succ', Fin.cons_succ] using hfac t

private theorem auxProdFlatMapReplicate {α β : Type*} [Monoid β] (l : List α) (e : α → ℕ)
    (g : α → β) :
    (((l.flatMap (fun a => List.replicate (e a) a)).map g).prod) =
      (l.map (fun a => g a ^ e a)).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons,
        List.prod_cons, List.map_replicate, List.prod_replicate]
      rw [ih]

private theorem auxDegreeForm {K : Type*} (f : K →₀ ℕ) :
    Finsupp.degree f = f.sum (fun _ e => e) := by
  show (∑ i ∈ f.support, f i) = f.sum (fun _ e => e)
  rfl

private theorem auxDecompTerm {K Λ : Type*} [LinearOrder K] [AddCommGroup Λ] (D : AddSubmonoid Λ)
    (parity : K → ZMod 2) (energy : D →+ ℝ)
    (T V : K → TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy)
    (a : K) (β : D) (n : K →₀ ℕ) (t : D × (K →₀ ℕ)) (k : ℤ)
    (hne : ((((T a).coeff t.1).coeff t.2 *
        (((TauCeti.NovikovSeries.single t.1 1) *
          (((t.2.support.sort).map (fun j => V j ^ t.2 j)).prod)).coeff β).coeff n).coeff k ≠ 0)) :
    ∃ (βs : Fin ((t.2.support.sort).flatMap (fun j => List.replicate (t.2 j) j)).length → D)
        (ns : Fin ((t.2.support.sort).flatMap (fun j => List.replicate (t.2 j) j)).length → K →₀ ℕ)
        (ks : Fin ((t.2.support.sort).flatMap (fun j => List.replicate (t.2 j) j)).length → ℤ)
        (k1 : ℤ),
        t.1 + ∑ s, βs s = β ∧ (∑ s, ns s) = n ∧ k1 + ∑ s, ks s = k ∧
        (((T a).coeff t.1).coeff t.2).coeff k1 ≠ 0 ∧
        ∀ s, (((V (((t.2.support.sort).flatMap
          (fun j => List.replicate (t.2 j) j)).get s)).coeff (βs s)).coeff (ns s)).coeff
          (ks s) ≠ 0 := by
    set js_flat : List K := (t.2.support.sort).flatMap (fun j => List.replicate (t.2 j) j) with hjsflat
    have hprod : ((((T a).coeff t.1).coeff t.2) *
        ((((TauCeti.NovikovSeries.single t.1 1) *
          (((t.2.support.sort).map (fun j => V j ^ t.2 j)).prod)).coeff β).coeff n)).coeff k ≠ 0 :=
      hne
    rw [HahnSeries.coeff_mul] at hprod
    obtain ⟨ij, hij, hijterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hprod
    obtain ⟨ha1, hb1⟩ := mul_ne_zero_iff.mp hijterm
    have hkadd : ij.1 + ij.2 = k := (Finset.mem_antidiagonal.mp hij).2.2
    have hab : (((TauCeti.NovikovSeries.single t.1 1) *
        (((t.2.support.sort).map (fun j => V j ^ t.2 j)).prod)).coeff β) ≠ 0 := by
      intro h0
      rw [h0] at hb1
      simp at hb1
    obtain ⟨u, v, huv, hu, hv⟩ :=
      TauCeti.NovikovSeries.exists_add_eq_of_coeff_mul_ne_zero hab
    have hu1 : u = t.1 := by
      by_contra hb
      exact hu (by rw [TauCeti.NovikovSeries.coeff_single_of_ne hb])
    subst hu1
    have hsum := TauCeti.NovikovSeries.coeff_mul_eq_sum
        (a := TauCeti.NovikovSeries.single t.1 1)
        (b := ((t.2.support.sort).map (fun j => V j ^ t.2 j)).prod) (h := β)
        (s := {(t.1, v)})
        (by intro p hp; simp only [Finset.mem_singleton] at hp; rw [hp]; exact huv)
        (by
          intro u' v' huv' hu' hv'
          simp only [Finset.mem_singleton]
          have hu1' : u' = t.1 := by
            by_contra hb
            exact hu' (by rw [TauCeti.NovikovSeries.coeff_single_of_ne hb])
          rw [hu1'] at huv'
          have hv1' : v' = v := Subtype.ext (add_left_cancel (congrArg Subtype.val (huv'.trans huv.symm)))
          exact Prod.ext hu1' hv1')
    have hprodVn := hb1
    rw [hsum] at hprodVn
    simp only [Finset.sum_singleton] at hprodVn
    rw [TauCeti.NovikovSeries.coeff_single_same, one_mul] at hprodVn
    have hnOSn : TauCeti.OddSquarefree parity n := by
      by_contra hbad
      exact hprodVn (by
        have h0 := TauCeti.SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree ((((t.2.support.sort).map (fun j => V j ^ t.2 j)).prod).coeff v) hbad
        rw [h0]
        simp)
    have hprodVn' : (((((js_flat).map V).prod).coeff v).coeff n).coeff ij.2 ≠ 0 := by
      have h1 : (((js_flat).map V).prod) =
          (((t.2.support.sort).map (fun j => V j ^ t.2 j)).prod) :=
        auxProdFlatMapReplicate t.2.support.sort t.2 V
      rwa [h1]
    obtain ⟨βs, ns, ks, hβs, hns_, hks_, hfac⟩ := auxNovikovListDecomp parity energy
      ((js_flat).map V) hnOSn hprodVn'
    set e : Fin js_flat.length ≃ Fin ((js_flat).map V).length :=
      finCongr (List.length_map _).symm with he
    refine ⟨fun s => βs (e s), fun s => ns (e s), fun s => ks (e s), ij.1, ?_, ?_, ?_, ha1, ?_⟩
    · rw [Equiv.sum_comp, hβs]
      exact huv
    · rw [Equiv.sum_comp]
      exact hns_
    · rw [Equiv.sum_comp, hks_]
      exact hkadd
    · intro s
      have hs := hfac (e s)
      simp only [List.get_eq_getElem, List.getElem_map] at hs
      exact hs

private theorem auxBaseRest {K Λ : Type*} [LinearOrder K] [AddCommGroup Λ] (D : AddSubmonoid Λ) [DecidableEq K]
    (parity : K → ZMod 2) (energy : D →+ ℝ)
    (T V : K → TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy)
    (hpos : ∀ β : D, β ≠ 0 → 0 < energy β)
    (hzero : ∀ (i : K) (k : ℤ), (((V i).coeff 0).coeff 0).coeff k = 0)
    (i m : K) (t : D × (K →₀ ℕ))
    (ht : ¬∃ j, t = (0, Finsupp.single j 1)) :
    (((T i).coeff t.1).coeff t.2 *
      (((TauCeti.NovikovSeries.single t.1 1) *
        (((t.2.support.sort).map (fun j => V j ^ t.2 j)).prod)).coeff 0).coeff
        (Finsupp.single m 1)) = 0 := by
  have henergy_nonneg : ∀ β : D, 0 ≤ energy β := by
    intro β
    by_cases hβ : β = 0
    · rw [hβ, map_zero]
    · exact (hpos β hβ).le
  by_contra hterm
  have hex : ∃ k, ((((T i).coeff t.1).coeff t.2 *
      (((TauCeti.NovikovSeries.single t.1 1) *
        (((t.2.support.sort).map (fun j => V j ^ t.2 j)).prod)).coeff 0).coeff
        (Finsupp.single m 1))).coeff k ≠ 0 := by
    by_contra hc
    exact hterm (HahnSeries.coeff_inj.mp (funext fun k => by
      by_contra hk
      exact hc ⟨k, hk⟩))
  obtain ⟨k, hk⟩ := hex
  obtain ⟨βs, ns, ks, k1, hβsum, hnsum, hksum, -, hfac⟩ :=
    auxDecompTerm D parity energy T V i 0 (Finsupp.single m 1) t k hk
  have hEsum : energy t.1 + ∑ s, energy (βs s) = 0 := by
    have h1 : energy (t.1 + ∑ s, βs s) = energy t.1 + ∑ s, energy (βs s) := by
      rw [map_add, map_sum]
    rw [hβsum] at h1
    simp only [map_zero] at h1
    exact h1.symm
  have ht1 : t.1 = 0 := by
    by_contra hne
    have h1 : (0 : ℝ) < energy t.1 := hpos t.1 hne
    have h2 : (0 : ℝ) ≤ ∑ s, energy (βs s) :=
      Finset.sum_nonneg (fun s _ => henergy_nonneg _)
    linarith
  have hβs0 : ∀ s, βs s = 0 := by
    intro s
    by_contra hne
    have h1 : (0 : ℝ) < energy (βs s) := hpos _ hne
    have h2 : energy (βs s) ≤ ∑ s, energy (βs s) :=
      Finset.single_le_sum (fun s _ => henergy_nonneg _) (Finset.mem_univ s)
    have h3 : (0 : ℝ) ≤ energy t.1 := henergy_nonneg _
    linarith
  have hlen : ((t.2.support.sort).flatMap (fun j => List.replicate (t.2 j) j)).length =
      Finsupp.degree t.2 := by
    rw [List.length_flatMap]
    simp only [List.length_replicate]
    rw [← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset, auxDegreeForm]
    simp only [Finsupp.sum]
  by_cases hdeg2 : 2 ≤ Finsupp.degree t.2
  · have hlen2 : 2 ≤ ((t.2.support.sort).flatMap
          (fun j => List.replicate (t.2 j) j)).length := by
        rw [hlen]
        exact hdeg2
    set s0 : Fin ((t.2.support.sort).flatMap (fun j => List.replicate (t.2 j) j)).length :=
      ⟨0, Nat.lt_of_lt_of_le (show (0 : ℕ) < 2 by decide) hlen2⟩ with hs0def
    set s1 : Fin ((t.2.support.sort).flatMap (fun j => List.replicate (t.2 j) j)).length :=
      ⟨1, Nat.lt_of_lt_of_le (show (1 : ℕ) < 2 by decide) hlen2⟩ with hs1def
    have hs01 : s0 ≠ s1 := fun h => Nat.zero_ne_one (congrArg Fin.val h)
    have hnsne : ∀ s, ns s ≠ 0 := by
      intro s hs0
      have hfacs := hfac s
      rw [hβs0 s, hs0] at hfacs
      exact hfacs (hzero _ _)
    have hdegge : ∀ s, 1 ≤ Finsupp.degree (ns s) := by
      intro s
      by_cases hd0 : Finsupp.degree (ns s) = 0
      · exfalso
        apply hnsne s
        ext j
        have hle := Finsupp.le_degree j (ns s)
        exact Nat.eq_zero_of_le_zero (hd0 ▸ hle)
      · exact Nat.pos_of_ne_zero hd0
    have hsumdeg : ∑ s, Finsupp.degree (ns s) = 1 := by
      rw [← map_sum (Finsupp.degree : (_ →₀ ℕ) →+ ℕ), hnsum, Finsupp.degree_single]
    have hle2 : Finsupp.degree (ns s0) + Finsupp.degree (ns s1) ≤
        ∑ s, Finsupp.degree (ns s) := by
      have h : (∑ x ∈ ({s0, s1} : Finset _), Finsupp.degree (ns x)) ≤
          ∑ s, Finsupp.degree (ns s) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun x _ _ => Nat.zero_le _)
      rwa [Finset.sum_pair hs01] at h
    have h01 := hdegge s0
    have h11 := hdegge s1
    have h2le : 2 ≤ Finsupp.degree (ns s0) + Finsupp.degree (ns s1) :=
      Nat.add_le_add h01 h11
    have h21 : (2 : ℕ) ≤ 1 := by
      rw [← hsumdeg]
      exact h2le.trans hle2
    exact (by decide : ¬ ((2 : ℕ) ≤ 1)) h21
  · by_cases hd1 : Finsupp.degree t.2 = 1
    · obtain ⟨j, hj⟩ := (Finsupp.degree_eq_one_iff _).mp hd1
      exact ht ⟨j, Prod.ext ht1 hj⟩
    · have hd0 : Finsupp.degree t.2 = 0 := by omega
      have hsum0 : (∑ s, ns s) = 0 := by simp [hlen, hd0]
      have h1 : (Finsupp.single m 1) m = 0 := by
        rw [← hnsum, hsum0]
        rfl
      simp at h1

private theorem auxLinTerm {K D : Type*} [LinearOrder K] [AddCommMonoid D]
    (parity : K → ZMod 2) (energy : D →+ ℝ)
    (T V : K → TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy)
    (a : K) (β : D) (n : K →₀ ℕ) (j : K) :
    (((T a).coeff 0).coeff (Finsupp.single j 1) *
      (((TauCeti.NovikovSeries.single 0 1) *
        ((((Finsupp.single j 1).support.sort).map
          (fun x => V x ^ (Finsupp.single j 1) x)).prod)).coeff β).coeff n) =
    ((T a).coeff 0).coeff (Finsupp.single j 1) * ((V j).coeff β).coeff n := by
    have hs : (Finsupp.single j 1).support = {j} := Finsupp.support_single j one_ne_zero
    rw [hs, Finset.sort_singleton]
    simp

private theorem auxGenCoeff {K D : Type*} [LinearOrder K] [AddCommMonoid D] [DecidableEq K] [DecidableEq D]
    (parity : K → ZMod 2) (energy : D →+ ℝ) (a : K) (β : D) (n : K →₀ ℕ) (k' : ℤ) :
    ((((TauCeti.NovikovSeries.single (0 : D)
      (TauCeti.SuperMvPowerSeries.X parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) a) :
      TauCeti.NovikovSeries
        (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy).coeff β).coeff
      n).coeff k') =
      if β = 0 ∧ n = Finsupp.single a 1 ∧ k' = 0 then 1 else 0 := by
  by_cases hβ0 : β = 0
  · subst hβ0
    by_cases hn : n = Finsupp.single a 1
    · subst hn
      by_cases hk : k' = 0
      · subst hk
        rw [TauCeti.NovikovSeries.coeff_single_same,
          TauCeti.SuperMvPowerSeries.coeff_X_same, HahnSeries.coeff_one]
        simp
      · rw [TauCeti.NovikovSeries.coeff_single_same,
          TauCeti.SuperMvPowerSeries.coeff_X_same, HahnSeries.coeff_one, if_neg hk]
        simp [hk]
    · rw [TauCeti.NovikovSeries.coeff_single_same,
        TauCeti.SuperMvPowerSeries.coeff_X_ne (by simp [hn] : n ≠ Finsupp.single a 1)]
      simp [hn]
  · rw [TauCeti.NovikovSeries.coeff_single_of_ne hβ0]
    simp [hβ0]

private theorem auxLinEq {K D : Type} [LinearOrder K] [AddCommMonoid D] [DecidableEq K] [DecidableEq D] [Fintype K]
    (parity : K → ZMod 2) (energy : D →+ ℝ)
    (T V : K → TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy)
    (a : K) (β : D) (n : K →₀ ℕ) (k' : ℤ) (Sfin : Finset (D × (K →₀ ℕ)))
    (hSfin : ∀ t, t ∉ Sfin → ((((T a).coeff t.1).coeff t.2 * (((TauCeti.NovikovSeries.single t.1 1) * (((t.2.support.sort).map (fun j => V j ^ t.2 j)).prod)).coeff β).coeff n)) = 0) :
    (∑ t ∈ Sfin.filter (fun t => ∃ j, t = (0, Finsupp.single j 1)),
      (((((T a).coeff t.1).coeff t.2 * (((TauCeti.NovikovSeries.single t.1 1) * (((t.2.support.sort).map (fun j => V j ^ t.2 j)).prod)).coeff β).coeff n)).coeff k')) =
    ∑ j, (((T a).coeff 0).coeff (Finsupp.single j 1) *
      ((V j).coeff β).coeff n).coeff k' := by
  classical
  have hI : Sfin.filter (fun t => ∃ j, t = (0, Finsupp.single j 1)) =
      Sfin ∩ Finset.univ.image (fun j => (0, Finsupp.single j 1)) := by
    ext t
    simp [Finset.mem_filter, Finset.mem_image, eq_comm]
  rw [hI, Finset.sum_subset Finset.inter_subset_right (fun t ht htS => by
    have ht0 : t ∉ Sfin := fun htSfin => htS (Finset.mem_inter.mpr ⟨htSfin, ht⟩)
    have hterm0 := hSfin t ht0
    rw [hterm0]
    simp)]
  rw [Finset.sum_image (by
    intro x _ y _ hxy
    have h1 : Finsupp.single x 1 = Finsupp.single y 1 := congrArg Prod.snd hxy
    by_contra hne
    have h2 : (Finsupp.single y 1) x = 0 := Finsupp.single_eq_of_ne hne
    have h3 : (Finsupp.single y 1) x = 1 := by
      have hcc := congrFun (congrArg DFunLike.coe h1.symm) x
      simpa using hcc
    rw [h2] at h3
    exact Nat.zero_ne_one h3)]
  exact Finset.sum_congr rfl (fun j _ => by rw [auxLinTerm parity energy T V a β n j])

private theorem auxSplit {K D : Type} [LinearOrder K] [AddCommMonoid D] [DecidableEq K] [DecidableEq D] [Fintype K]
    (parity : K → ZMod 2) (energy : D →+ ℝ)
    (T V : K → TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy)
    (generator : K → TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy)
    (hsub : ∀ a : K, NovikovSuperSubstitution parity energy V (T a) (generator a))
    (Sfin : ∀ (a : K) (β : D) (n : K →₀ ℕ), Finset (D × (K →₀ ℕ)))
    (hSfin : ∀ (a : K) (β : D) (n : K →₀ ℕ) (t : D × (K →₀ ℕ)), t ∉ Sfin a β n →
      ((((T a).coeff t.1).coeff t.2 * (((TauCeti.NovikovSeries.single t.1 1) * (((t.2.support.sort).map (fun j => V j ^ t.2 j)).prod)).coeff β).coeff n)) = 0) :
    ∀ (a : K) (β : D) (n : K →₀ ℕ) (k' : ℤ),
      (∑ t ∈ Sfin a β n, (((((T a).coeff t.1).coeff t.2 * (((TauCeti.NovikovSeries.single t.1 1) * (((t.2.support.sort).map (fun j => V j ^ t.2 j)).prod)).coeff β).coeff n)).coeff k')) =
      (∑ j, (((T a).coeff 0).coeff (Finsupp.single j 1) *
        ((V j).coeff β).coeff n).coeff k') +
      (∑ t ∈ (Sfin a β n).filter (fun t => ¬∃ j, t = (0, Finsupp.single j 1)),
        (((((T a).coeff t.1).coeff t.2 * (((TauCeti.NovikovSeries.single t.1 1) * (((t.2.support.sort).map (fun j => V j ^ t.2 j)).prod)).coeff β).coeff n)).coeff k')) := by
  classical
  intro a β n k'
  rw [← Finset.sum_filter_add_sum_filter_not (p := fun t => ∃ j, t = (0, Finsupp.single j 1)),
    auxLinEq parity energy T V a β n k' (Sfin a β n) (hSfin a β n)]

private theorem auxSubFin {K D : Type} [LinearOrder K] [AddCommMonoid D]
    (parity : K → ZMod 2) (energy : D →+ ℝ)
    (T V : K → TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy)
    (hTV : ∀ a : K, NovikovSuperSubstitution parity energy V (T a)
      (TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.X parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) a) :
        TauCeti.NovikovSeries
          (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy))
    (a : K) (β : D) (n : K →₀ ℕ) :
    ∃ Sfin : Finset (D × (K →₀ ℕ)), ∀ t, t ∉ Sfin →
      ((((T a).coeff t.1).coeff t.2 *
        (((TauCeti.NovikovSeries.single t.1 1) *
          (((t.2.support.sort).map (fun j => V j ^ t.2 j)).prod)).coeff β).coeff n) = 0) := by
  obtain ⟨hfin, -⟩ := (NovikovSuperSubstitution_def parity energy V (T a)
    (TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.X parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) a))).mp
    (hTV a) β n
  refine ⟨hfin.toFinset, fun t ht => ?_⟩
  rw [Set.Finite.mem_toFinset] at ht
  exact Function.notMem_support.mp ht

private theorem auxFlatWeightSum {K : Type*} [DecidableEq K] [LinearOrder K]
    (m : K →₀ ℕ) (deg : K → ℕ) :
    m.sum (fun j e => (e : ℤ) * (2 - (deg j : ℤ))) =
      ∑ s : Fin ((m.support.sort).flatMap (fun j => List.replicate (m j) j)).length,
        (2 - (deg (((m.support.sort).flatMap
          (fun j => List.replicate (m j) j)).get s) : ℤ)) := by
  have hlist : ∀ l : List K,
      ((l.flatMap (fun j => List.replicate (m j) j)).map
        (fun j => (2 - (deg j : ℤ)))).sum =
      (l.map (fun j => (m j : ℤ) * (2 - (deg j : ℤ)))).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_replicate,
          List.sum_replicate, List.map_cons, List.sum_cons]
        rw [ih]
        simp [nsmul_eq_mul]
  simp only [List.get_eq_getElem]
  rw [Fin.sum_univ_fun_getElem _ (fun j => (2 - (deg j : ℤ))), hlist]
  show (∑ j ∈ m.support, (m j : ℤ) * (2 - (deg j : ℤ))) = _
  rw [← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]

private theorem auxSingleForm {K D : Type*} [AddCommMonoid D]
    (parity : K → ZMod 2) (energy : D →+ ℝ)
    (T : K → TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy)
    (deg : K → ℕ)
    (hTsingle : ∀ (i j : K) (k : ℤ),
      (((T i).coeff 0).coeff (Finsupp.single j 1)).coeff k ≠ 0 →
      2 * k = (deg i : ℤ) - (deg j : ℤ)) :
    ∀ i j, ((T i).coeff 0).coeff (Finsupp.single j 1) =
      HahnSeries.single (((deg i : ℤ) - (deg j : ℤ)) / 2)
        (if (2 : ℤ) ∣ ((deg i : ℤ) - (deg j : ℤ)) then
          (((T i).coeff 0).coeff (Finsupp.single j 1)).coeff
            (((deg i : ℤ) - (deg j : ℤ)) / 2)
        else 0) := by
  intro i j
  ext k
  by_cases hev : (2 : ℤ) ∣ ((deg i : ℤ) - (deg j : ℤ))
  · rw [if_pos hev, HahnSeries.coeff_single]
    by_cases hk : k = ((deg i : ℤ) - (deg j : ℤ)) / 2
    · subst hk
      rw [if_pos rfl]
    · rw [if_neg hk]
      by_contra hne
      exact hk (by have h2 := hTsingle i j k hne; omega)
  · rw [if_neg hev, HahnSeries.coeff_single]
    by_cases hk : k = ((deg i : ℤ) - (deg j : ℤ)) / 2
    · subst hk
      rw [if_pos rfl]
      by_contra hne
      exact hev ⟨(((deg i : ℤ) - (deg j : ℤ)) / 2), (hTsingle i j _ hne).symm⟩
    · rw [if_neg hk]
      by_contra hne
      exact hk (by have h2 := hTsingle i j k hne; omega)

private theorem auxDetNe {K Λ : Type} [LinearOrder K] [DecidableEq K] [Fintype K]
    [AddCommGroup Λ] (D : AddSubmonoid Λ)
    (parity : K → ZMod 2) (energy : D →+ ℝ)
    (T V : K → TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy)
    (deg : K → ℕ)
    (hpos : ∀ β : D, β ≠ 0 → 0 < energy β)
    (hzero : ∀ (i : K) (k : ℤ), (((V i).coeff 0).coeff 0).coeff k = 0)
    (hTV : ∀ a : K, NovikovSuperSubstitution parity energy V (T a)
      (TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.X parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) a) :
        TauCeti.NovikovSeries
          (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy))
    (hTsingle : ∀ (i j : K) (k : ℤ),
      (((T i).coeff 0).coeff (Finsupp.single j 1)).coeff k ≠ 0 →
      2 * k = (deg i : ℤ) - (deg j : ℤ)) :
    Matrix.det (fun i j => if (2 : ℤ) ∣ ((deg i : ℤ) - (deg j : ℤ)) then
      (((T i).coeff 0).coeff (Finsupp.single j 1)).coeff
        (((deg i : ℤ) - (deg j : ℤ)) / 2)
    else 0) ≠ 0 := by
  classical
  set M : Matrix K K ℂ := fun i j =>
    if (2 : ℤ) ∣ ((deg i : ℤ) - (deg j : ℤ)) then
      (((T i).coeff 0).coeff (Finsupp.single j 1)).coeff
        (((deg i : ℤ) - (deg j : ℤ)) / 2)
    else 0 with hM
  have hgen : ∀ (a : K) (β : D) (n : K →₀ ℕ) (k' : ℤ),
      ((((TauCeti.NovikovSeries.single (0 : D)
        (TauCeti.SuperMvPowerSeries.X parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) a) :
        TauCeti.NovikovSeries
          (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy).coeff β).coeff
        n).coeff k') = if β = 0 ∧ n = Finsupp.single a 1 ∧ k' = 0 then 1 else 0 :=
    fun a β n k' => auxGenCoeff parity energy a β n k'
  choose Sfin hSfin using (fun a β n => auxSubFin parity energy T V hTV a β n)
  have hsplit := auxSplit parity energy T V
    (fun a => TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.X parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) a))
    hTV Sfin hSfin
  have hbase_rest := auxBaseRest D parity energy T V hpos hzero
  set Amat : Matrix K K (LaurentSeries ℂ) :=
    fun i j => ((T i).coeff 0).coeff (Finsupp.single j 1) with hAmat
  set Bmat : Matrix K K (LaurentSeries ℂ) :=
    fun i j => ((V i).coeff 0).coeff (Finsupp.single j 1) with hBmat
  have hAform : ∀ i j, Amat i j =
      HahnSeries.single (((deg i : ℤ) - (deg j : ℤ)) / 2) (M i j) := by
    intro i j
    exact auxSingleForm parity energy T deg hTsingle i j
  have hCsingle : ∀ a : ℂ, HahnSeries.C a = HahnSeries.single 0 a := fun a => rfl
  set Smat : Matrix K K (LaurentSeries ℂ) :=
    Matrix.diagonal (fun j => HahnSeries.single (-((deg j : ℤ) / 2)) 1) with hSmat
  set SmatInv : Matrix K K (LaurentSeries ℂ) :=
    Matrix.diagonal (fun j => HahnSeries.single ((deg j : ℤ) / 2) 1) with hSmatInv
  have hSinvS : SmatInv * Smat = 1 := by
    rw [hSmatInv, hSmat, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [HahnSeries.single_mul_single, hCsingle]
    · simp [hij]
  have hAeq : Amat = SmatInv * (M.map HahnSeries.C) * Smat := by
    ext i j
    rw [hAform i j]
    by_cases hev : (2 : ℤ) ∣ ((deg i : ℤ) - (deg j : ℤ))
    · have hexp : ((deg i : ℤ) / 2) + (-((deg j : ℤ) / 2)) =
          ((deg i : ℤ) - (deg j : ℤ)) / 2 := by
        obtain ⟨c, hc⟩ := hev
        omega
      simp only [Matrix.mul_apply, Matrix.map_apply, hSmatInv, hSmat, Matrix.diagonal_apply,
        mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, hCsingle, HahnSeries.single_mul_single, one_mul, mul_one,
        zero_add, add_zero, hexp]
      show _ = ((HahnSeries.single ((deg i : ℤ) / 2) 1 * HahnSeries.single 0 (M i j) *
        HahnSeries.single (-((deg j : ℤ) / 2)) 1).coeff _)
      simp only [HahnSeries.single_mul_single, one_mul, mul_one, zero_add, add_zero, hexp]
    · have hM0 : M i j = 0 := by
        show (if (2 : ℤ) ∣ ((deg i : ℤ) - (deg j : ℤ)) then _ else (0 : ℂ)) = 0
        rw [if_neg hev]
      simp only [Matrix.mul_apply, Matrix.map_apply, hSmatInv, hSmat, Matrix.diagonal_apply,
        mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, hCsingle, HahnSeries.single_mul_single, one_mul, mul_one,
        zero_add, add_zero, hM0]
      simp [HahnSeries.single_mul_single, HahnSeries.coeff_single]
  have hAB : Amat * Bmat = 1 := by
    ext i m k
    obtain ⟨hfin, heq0⟩ := (NovikovSuperSubstitution_def parity energy V (T i)
      (TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.X parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) i))).mp
      (hTV i) 0 (Finsupp.single m 1)
    simp only [] at heq0 hfin
    have hmat : ((Amat * Bmat) i m).coeff k =
        ∑ j, (((T i).coeff 0).coeff (Finsupp.single j 1) *
          ((V j).coeff 0).coeff (Finsupp.single m 1)).coeff k := by
      rw [Matrix.mul_apply, HahnSeries.coeff_sum]
    have h1mat : ((1 : Matrix K K (LaurentSeries ℂ)) i m).coeff k =
        if (0 : D) = 0 ∧ Finsupp.single m 1 = Finsupp.single i 1 ∧ k = 0 then 1 else 0 := by
      by_cases him : i = m
      · subst him
        by_cases hk : k = 0
        · subst hk
          simp [HahnSeries.coeff_one]
        · simp [HahnSeries.coeff_one, hk]
      · simp [him, Ne.symm him, Finsupp.single_eq_single_iff]
    have hsplit' := hsplit i 0 (Finsupp.single m 1) k
    have hsAB : Function.support (fun t : D × (K →₀ ℕ) =>
        (((T i).coeff t.1).coeff t.2 *
          (((TauCeti.NovikovSeries.single t.1 1) *
            (((t.2.support.sort).map (fun j => V j ^ t.2 j)).prod)).coeff 0).coeff
            (Finsupp.single m 1))) ⊆ ↑(Sfin i 0 (Finsupp.single m 1)) := by
      intro t ht
      rw [Function.mem_support] at ht
      by_contra hmem
      exact ht (hSfin i 0 (Finsupp.single m 1) t (fun htS => hmem (Finset.mem_coe.mpr htS)))
    rw [hmat, h1mat, ← hgen i 0 (Finsupp.single m 1) k]
    conv_rhs => rw [heq0, finsum_eq_sum_of_support_subset _ hsAB,
      HahnSeries.coeff_sum]
    rw [hsplit']
    symm
    rw [add_eq_left]
    apply Finset.sum_eq_zero
    intro t ht
    have ht0 := hbase_rest i m t (Finset.mem_filter.mp ht).2
    rw [ht0]
    simp
  have hdetAne : Amat.det ≠ 0 := by
    have hdet : Amat.det * Bmat.det = 1 := by
      rw [← Matrix.det_mul, hAB, Matrix.det_one]
    intro h0
    rw [h0, zero_mul] at hdet
    exact zero_ne_one hdet
  have hdetA : Amat.det = (M.map HahnSeries.C).det := by
    have hSS : SmatInv.det * Smat.det = 1 := by
      rw [← Matrix.det_mul, hSinvS, Matrix.det_one]
    rw [hAeq, Matrix.det_mul, Matrix.det_mul]
    calc (SmatInv.det * (M.map HahnSeries.C).det) * Smat.det
        = (M.map HahnSeries.C).det * (SmatInv.det * Smat.det) := by ring
      _ = (M.map HahnSeries.C).det := by rw [hSS, mul_one]
  have hdetMc : (M.map HahnSeries.C).det = HahnSeries.C M.det :=
    (RingHom.map_det (HahnSeries.C : ℂ →+* LaurentSeries ℂ) M).symm
  have hdetM : M.det ≠ 0 := by
    intro h0
    apply hdetAne
    rw [hdetA, hdetMc, h0, map_zero]
  exact hdetM

private theorem auxKey {K Λ : Type} [LinearOrder K] [DecidableEq K] [Fintype K]
    [AddCommGroup Λ] (D : AddSubmonoid Λ)
    (parity : K → ZMod 2) (energy : D →+ ℝ)
    (T V : K → TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy)
    (deg : K → ℕ) (L : D →+ ℤ)
    (hpos : ∀ β : D, β ≠ 0 → 0 < energy β)
    (hfin : ∀ B : ℝ, {β : D | energy β < B}.Finite)
    (hpar : ∀ j, Odd (deg j) → parity j = 1)
    (hzero : ∀ (i : K) (k : ℤ), (((V i).coeff 0).coeff 0).coeff k = 0)
    (hTV : ∀ a : K, NovikovSuperSubstitution parity energy V (T a)
      (TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.X parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) a) :
        TauCeti.NovikovSeries
          (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy))
    (hTgrade : ∀ (i : K) (β : D) (n : K →₀ ℕ) (k : ℤ),
      (∀ j, Odd (deg j) → n j ≤ 1) →
      (((T i).coeff β).coeff n).coeff k ≠ 0 →
      L β + (-2) * k + n.sum (fun j m => (m : ℤ) * (2 - (deg j : ℤ))) =
        2 - (deg i : ℤ)) :
    ∀ (i : K) (β : D) (n : K →₀ ℕ) (k : ℤ),
      (∀ j, Odd (deg j) → n j ≤ 1) →
      (((V i).coeff β).coeff n).coeff k ≠ 0 →
      L β + (-2) * k + n.sum (fun j m => (m : ℤ) * (2 - (deg j : ℤ))) =
        2 - (deg i : ℤ) := by
  classical
  have henergy_nonneg : ∀ β : D, 0 ≤ energy β := by
    intro β
    by_cases hβ : β = 0
    · rw [hβ, map_zero]
    · exact (hpos β hβ).le
  have hwadd : ∀ (j : K) (a b : ℕ), ((a + b : ℕ) : ℤ) * (2 - (deg j : ℤ)) =
      ((a : ℤ) * (2 - (deg j : ℤ))) + ((b : ℤ) * (2 - (deg j : ℤ))) := by
    intro j a b
    push_cast
    ring
  have hw0 : ∀ j : K, ((0 : ℕ) : ℤ) * (2 - (deg j : ℤ)) = 0 := fun j => by simp
  have hTsingle : ∀ (i j : K) (k : ℤ),
      (((T i).coeff 0).coeff (Finsupp.single j 1)).coeff k ≠ 0 →
      2 * k = (deg i : ℤ) - (deg j : ℤ) := by
    intro i j k hne
    have hw := hTgrade i 0 (Finsupp.single j 1) k (fun t _ => by
      by_cases h : t = j <;> simp [h, Finsupp.single_apply]) hne
    rw [Finsupp.sum_single_index (by simp : ((0 : ℕ) : ℤ) * (2 - (deg j : ℤ)) = 0)] at hw
    simp only [map_zero, Nat.cast_one, one_mul, zero_add] at hw
    linarith [hw]
  set M : Matrix K K ℂ := fun i j =>
    if (2 : ℤ) ∣ ((deg i : ℤ) - (deg j : ℤ)) then
      (((T i).coeff 0).coeff (Finsupp.single j 1)).coeff
        (((deg i : ℤ) - (deg j : ℤ)) / 2)
    else 0 with hM
  have hdetM : M.det ≠ 0 := auxDetNe D parity energy T V deg hpos hzero hTV hTsingle
  have hAform : ∀ i j, ((T i).coeff 0).coeff (Finsupp.single j 1) =
      HahnSeries.single (((deg i : ℤ) - (deg j : ℤ)) / 2) (M i j) :=
    fun i j => auxSingleForm parity energy T deg hTsingle i j
  have hgen : ∀ (a : K) (β : D) (n : K →₀ ℕ) (k' : ℤ),
      ((((TauCeti.NovikovSeries.single (0 : D)
        (TauCeti.SuperMvPowerSeries.X parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) a) :
        TauCeti.NovikovSeries
          (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy).coeff β).coeff
        n).coeff k') = if β = 0 ∧ n = Finsupp.single a 1 ∧ k' = 0 then 1 else 0 :=
    fun a β n k' => auxGenCoeff parity energy a β n k'
  choose Sfin hSfin using (fun a β n => auxSubFin parity energy T V hTV a β n)
  have hsplit := auxSplit parity energy T V
    (fun a => TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.X parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) a))
    hTV Sfin hSfin
  set rank : D → ℕ := fun β => (hfin (energy β)).toFinset.card with hrank
  have hrank_lt : ∀ {β β' : D}, energy β' < energy β → rank β' < rank β := by
    intro β β' hlt
    show (hfin (energy β')).toFinset.card < (hfin (energy β)).toFinset.card
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [Set.Finite.mem_toFinset] at hx ⊢
      exact hx.trans hlt
    · intro heq
      have hmem : β' ∈ (hfin (energy β)).toFinset := by
        rw [Set.Finite.mem_toFinset]
        exact hlt
      rw [← heq] at hmem
      rw [Set.Finite.mem_toFinset] at hmem
      exact lt_irrefl _ (show energy β' < energy β' from hmem)
  have hrank_eq : ∀ {β β' : D}, energy β' = energy β → rank β' = rank β := by
    intro β β' hEq
    show (hfin (energy β')).toFinset.card = (hfin (energy β)).toFinset.card
    rw [hEq]
  have key : ∀ (R d : ℕ) (β : D) (n : K →₀ ℕ) (i : K) (k : ℤ),
      rank β = R → Finsupp.degree n = d → (∀ j, Odd (deg j) → n j ≤ 1) →
      (((V i).coeff β).coeff n).coeff k ≠ 0 →
      L β + (-2) * k + n.sum (fun j m => (m : ℤ) * (2 - (deg j : ℤ))) =
        2 - (deg i : ℤ) := by
    intro R
    induction R using Nat.strong_induction_on with
    | _ R IHR =>
      intro d
      induction d using Nat.strong_induction_on with
      | _ d IHd =>
        intro β n i k hR hd hodd hne
        by_cases h00 : β = 0 ∧ n = 0
        · obtain ⟨rfl, rfl⟩ := h00
          exact absurd (hzero i k) hne
        have hOddOf : ∀ (m : K →₀ ℕ), TauCeti.OddSquarefree parity m →
            ∀ j, Odd (deg j) → m j ≤ 1 :=
          fun m hm j hj => (TauCeti.oddSquarefree_iff.mp hm) j (hpar j hj)
        have heq : ∀ (a : K) (k' : ℤ),
            ((((TauCeti.NovikovSeries.single (0 : D)
              (TauCeti.SuperMvPowerSeries.X parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) a) :
              TauCeti.NovikovSeries
                (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy).coeff β).coeff
              n).coeff k') =
            (∑ j, (((T a).coeff 0).coeff (Finsupp.single j 1) *
              ((V j).coeff β).coeff n).coeff k') +
            (∑ t ∈ (Sfin a β n).filter (fun t => ¬∃ j, t = (0, Finsupp.single j 1)),
              (((((T a).coeff t.1).coeff t.2 *
                (((TauCeti.NovikovSeries.single t.1 1) *
                  (((t.2.support.sort).map (fun j => V j ^ t.2 j)).prod)).coeff β).coeff n)).coeff k')) := by
          intro a k'
          have hs2 : Function.support (fun t : D × (K →₀ ℕ) =>
              (((T a).coeff t.1).coeff t.2 *
                (((TauCeti.NovikovSeries.single t.1 1) *
                  (((t.2.support.sort).map (fun j => V j ^ t.2 j)).prod)).coeff β).coeff n)) ⊆
              ↑(Sfin a β n) := by
            intro t ht
            rw [Function.mem_support] at ht
            by_contra hmem
            exact ht (hSfin a β n t (fun htS => hmem (Finset.mem_coe.mpr htS)))
          obtain ⟨hfin2, heq0⟩ := (NovikovSuperSubstitution_def parity energy V (T a)
            (TauCeti.NovikovSeries.single 0
              (TauCeti.SuperMvPowerSeries.X parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) a))).mp
            (hTV a) β n
          simp only [] at heq0 hfin2
          have hcoeff := congrArg (fun y : LaurentSeries ℂ => y.coeff k') heq0
          rw [finsum_eq_sum_of_support_subset _ hs2, HahnSeries.coeff_sum] at hcoeff
          rw [hcoeff]
          exact hsplit a β n k'
        have hnonlin : ∀ (a : K) (k' : ℤ),
            L β + (-2) * k' + n.sum (fun j m => (m : ℤ) * (2 - (deg j : ℤ))) ≠
              2 - (deg a : ℤ) →
            ∀ t, (¬∃ j, t = (0, Finsupp.single j 1)) →
            (((((T a).coeff t.1).coeff t.2 *
              (((TauCeti.NovikovSeries.single t.1 1) *
                (((t.2.support.sort).map (fun j => V j ^ t.2 j)).prod)).coeff β).coeff n)).coeff k') = 0 := by
          intro a k' hwfail t htlin
          by_contra hne0
          obtain ⟨βs, ns, ks, k1, hβsum, hnsum, hksum, hsrc, hfac⟩ :=
            auxDecompTerm D parity energy T V a β n t k' hne0
          have hsrcNe : ((T a).coeff t.1).coeff t.2 ≠ 0 := by
            intro hz
            apply hsrc
            rw [hz]
            simp
          have hodd_m : ∀ j, Odd (deg j) → t.2 j ≤ 1 := by
            apply hOddOf
            by_contra hbad
            exact hsrcNe (TauCeti.SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hbad)
          have hsrcW := hTgrade a t.1 t.2 k1 hodd_m hsrc
          have hlen : ((t.2.support.sort).flatMap (fun j => List.replicate (t.2 j) j)).length = Finsupp.degree t.2 := by
            rw [List.length_flatMap]
            simp only [List.length_replicate]
            rw [← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset,
              auxDegreeForm]
            simp only [Finsupp.sum]
          have hEβ : energy β = energy t.1 + ∑ s, energy (βs s) := by
            have h1 : energy (t.1 + ∑ s, βs s) = energy t.1 + ∑ s, energy (βs s) := by
              rw [map_add, map_sum]
            rw [hβsum] at h1
            exact h1
          have hfacW : ∀ s, L (βs s) + (-2) * (ks s) +
              (ns s).sum (fun j m => (m : ℤ) * (2 - (deg j : ℤ))) =
              2 - (deg (((t.2.support.sort).flatMap (fun j => List.replicate (t.2 j) j)).get s) : ℤ) := by
            intro s
            have hodd_ns : ∀ j, Odd (deg j) → (ns s) j ≤ 1 := by
              intro j hj
              have hle : (ns s) j ≤ n j := by
                have e1 := congrArg (fun f : K →₀ ℕ => f j) hnsum
                simp only [Finsupp.finsetSum_apply] at e1
                rw [← e1]
                exact Finset.single_le_sum (f := fun x => (ns x) j) (fun x _ => Nat.zero_le _) (Finset.mem_univ s)
              exact le_trans hle (hodd j hj)
            have hEs_le : energy (βs s) ≤ energy β := by
              have h1 : energy (βs s) ≤ ∑ s', energy (βs s') :=
                Finset.single_le_sum (fun x _ => henergy_nonneg _) (Finset.mem_univ s)
              have h2 : (0 : ℝ) ≤ energy t.1 := henergy_nonneg _
              linarith
            by_cases hElt : energy (βs s) < energy β
            · exact IHR (rank (βs s)) (by rw [← hR]; exact hrank_lt hElt)
                (Finsupp.degree (ns s)) (βs s) (ns s) (((t.2.support.sort).flatMap (fun j => List.replicate (t.2 j) j)).get s) (ks s) rfl rfl
                hodd_ns (hfac s)
            · have hEeq : energy (βs s) = energy β :=
                le_antisymm hEs_le (le_of_not_gt hElt)
              have hsumE : ∑ s', energy (βs s') = energy (βs s) := by
                have h1 : energy (βs s) ≤ ∑ s', energy (βs s') :=
                  Finset.single_le_sum (fun x _ => henergy_nonneg _) (Finset.mem_univ s)
                have h2 : (0 : ℝ) ≤ energy t.1 := henergy_nonneg _
                linarith
              have ht1E : energy t.1 = 0 := by linarith
              have ht10 : t.1 = 0 := by
                by_contra hne0'
                have h1 : (0 : ℝ) < energy t.1 := hpos _ hne0'
                linarith
              have hother0 : ∀ s' : Fin ((t.2.support.sort).flatMap (fun j => List.replicate (t.2 j) j)).length, s' ≠ s → βs s' = 0 := by
                intro s' hs'
                have hpair : energy (βs s) + energy (βs s') ≤ ∑ s'', energy (βs s'') := by
                  have h : (∑ x ∈ ({s, s'} : Finset _), energy (βs x)) ≤
                      ∑ s'', energy (βs s'') :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                      (fun x _ _ => henergy_nonneg (βs x))
                  rwa [Finset.sum_pair (Ne.symm hs')] at h
                have hE0 : energy (βs s') = 0 := by
                  have hn1 := henergy_nonneg (βs s)
                  have hn2 := henergy_nonneg (βs s')
                  linarith
                by_contra hne0'
                have h1 : (0 : ℝ) < energy (βs s') := hpos _ hne0'
                linarith
              have hL2 : 2 ≤ ((t.2.support.sort).flatMap (fun j => List.replicate (t.2 j) j)).length := by
                by_contra hlt
                have hdle : Finsupp.degree t.2 ≤ 1 := by omega
                by_cases hd1 : Finsupp.degree t.2 = 1
                · obtain ⟨j, hj⟩ := (Finsupp.degree_eq_one_iff _).mp hd1
                  exact htlin ⟨j, Prod.ext ht10 hj⟩
                · have hd0 : Finsupp.degree t.2 = 0 := by omega
                  have hzl : ((t.2.support.sort).flatMap (fun j => List.replicate (t.2 j) j)).length = 0 := by rw [hlen, hd0]
                  have hslt := s.isLt
                  omega
              obtain ⟨s', hs'⟩ : ∃ s' : Fin ((t.2.support.sort).flatMap (fun j => List.replicate (t.2 j) j)).length, s' ≠ s := by
                by_cases hs0 : s = ⟨0, by omega⟩
                · exact ⟨⟨1, by omega⟩, by
                    rw [hs0]
                    intro hcon
                    exact Nat.zero_ne_one (congrArg Fin.val hcon).symm⟩
                · exact ⟨⟨0, by omega⟩, fun hcon => hs0 hcon.symm⟩
              have hdeg_other : 1 ≤ Finsupp.degree (ns s') := by
                by_cases hd0 : Finsupp.degree (ns s') = 0
                · exfalso
                  have hns0 : ns s' = 0 := by
                    ext j
                    have hle := Finsupp.le_degree j (ns s')
                    exact Nat.eq_zero_of_le_zero (hd0 ▸ hle)
                  have hfacs := hfac s'
                  rw [hother0 s' hs', hns0] at hfacs
                  exact hfacs (hzero _ _)
                · exact Nat.pos_of_ne_zero hd0
              have hdeg_lt : Finsupp.degree (ns s) < Finsupp.degree n := by
                have hsumdeg : (∑ s'', Finsupp.degree (ns s'')) = Finsupp.degree n := by
                  rw [← map_sum (Finsupp.degree : (_ →₀ ℕ) →+ ℕ), hnsum]
                have hpair : Finsupp.degree (ns s) + Finsupp.degree (ns s') ≤
                    ∑ s'', Finsupp.degree (ns s'') := by
                  have h : (∑ x ∈ ({s, s'} : Finset _), Finsupp.degree (ns x)) ≤
                      ∑ s'', Finsupp.degree (ns s'') :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                      (fun x _ _ => Nat.zero_le _)
                  rwa [Finset.sum_pair (Ne.symm hs')] at h
                omega
              exact IHd (Finsupp.degree (ns s)) (by rw [← hd]; exact hdeg_lt)
                (βs s) (ns s) (((t.2.support.sort).flatMap (fun j => List.replicate (t.2 j) j)).get s) (ks s) (by rw [← hR]; exact hrank_eq hEeq)
                rfl hodd_ns (hfac s)
          have hLβ : L β = L t.1 + ∑ s, L (βs s) := by
            have h1 : L (t.1 + ∑ s, βs s) = L t.1 + ∑ s, L (βs s) := by
              rw [map_add, map_sum]
            rw [hβsum] at h1
            exact h1
          have hsum_ns : n.sum (fun j m => (m : ℤ) * (2 - (deg j : ℤ))) =
              ∑ s, (ns s).sum (fun j m => (m : ℤ) * (2 - (deg j : ℤ))) := by
            rw [← hnsum, (Finsupp.sum_finsetSum_index hw0 hwadd).symm]
          have hsum_m : t.2.sum (fun j m => (m : ℤ) * (2 - (deg j : ℤ))) =
              ∑ s, (2 - (deg (((t.2.support.sort).flatMap (fun j => List.replicate (t.2 j) j)).get s) : ℤ)) :=
            auxFlatWeightSum t.2 deg
          have hfacSum : (∑ s, L (βs s)) + (∑ s, (-2) * (ks s)) +
              (∑ s, (ns s).sum (fun j m => (m : ℤ) * (2 - (deg j : ℤ)))) =
              ∑ s, (2 - (deg (((t.2.support.sort).flatMap (fun j => List.replicate (t.2 j) j)).get s) : ℤ)) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun s _ => hfacW s)
          have hk' : (-2) * k' = (-2) * k1 + ∑ s, (-2) * (ks s) := by
            rw [← hksum, mul_add, Finset.mul_sum]
          apply hwfail
          rw [hLβ, hk', hsum_ns]
          linarith [hsrcW, hfacSum, hsum_m]
        have hlin : ∀ (a : K) (k' : ℤ),
            (∑ j, (((T a).coeff 0).coeff (Finsupp.single j 1) *
              ((V j).coeff β).coeff n).coeff k') =
            ∑ j, M a j * (((V j).coeff β).coeff n).coeff
              (k' - ((deg a : ℤ) - (deg j : ℤ)) / 2) := by
          intro a k'
          apply Finset.sum_congr rfl
          intro j _
          rw [hAform a j, HahnSeries.coeff_single_mul]
        by_contra hwfail
        set U : K → ℂ := fun j =>
          if (2 : ℤ) ∣ ((deg j : ℤ) - (deg i : ℤ)) then
            (((V j).coeff β).coeff n).coeff (k + ((deg j : ℤ) - (deg i : ℤ)) / 2)
          else 0 with hU
        have hUi : U i ≠ 0 := by
          have h1 : U i = (((V i).coeff β).coeff n).coeff k := by
            show (if (2 : ℤ) ∣ ((deg i : ℤ) - (deg i : ℤ)) then
              (((V i).coeff β).coeff n).coeff (k + ((deg i : ℤ) - (deg i : ℤ)) / 2)
            else 0) = _
            rw [if_pos (by simp : (2 : ℤ) ∣ ((deg i : ℤ) - (deg i : ℤ)))]
            simp
          rw [h1]
          exact hne
        have hM0 : ∀ a j, ¬(2 : ℤ) ∣ ((deg a : ℤ) - (deg j : ℤ)) → M a j = 0 := by
          intro a j hj
          show (if (2 : ℤ) ∣ ((deg a : ℤ) - (deg j : ℤ)) then _ else (0 : ℂ)) = 0
          rw [if_neg hj]
        have hMU : Matrix.mulVec M U = 0 := by
          funext a
          have happly : (Matrix.mulVec M U) a = ∑ j, M a j * U j := by
            simp [Matrix.mulVec, dotProduct]
          rw [happly]
          show (∑ j, M a j * U j) = 0
          by_cases ha : (2 : ℤ) ∣ ((deg a : ℤ) - (deg i : ℤ))
          · set ka : ℤ := k + ((deg a : ℤ) - (deg i : ℤ)) / 2 with hka
            have hweight_a : L β + (-2) * ka +
                n.sum (fun j m => (m : ℤ) * (2 - (deg j : ℤ))) ≠ 2 - (deg a : ℤ) := by
              intro hw
              apply hwfail
              obtain ⟨c, hc⟩ := ha
              have h2ka : 2 * ka = 2 * k + ((deg a : ℤ) - (deg i : ℤ)) := by
                show 2 * (k + ((deg a : ℤ) - (deg i : ℤ)) / 2) = _
                omega
              linarith [hw, h2ka]
            have hgen0 : ((((TauCeti.NovikovSeries.single (0 : D)
                (TauCeti.SuperMvPowerSeries.X parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) a) :
                TauCeti.NovikovSeries
                  (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy).coeff β).coeff
                n).coeff ka) = 0 := by
              have hne_cond : ¬(β = 0 ∧ n = Finsupp.single a 1 ∧ ka = 0) := by
                rintro ⟨hβ0, hn0, hk0⟩
                apply hweight_a
                rw [hβ0, hn0, hk0]
                simp only [map_zero, mul_zero, zero_add]
                rw [Finsupp.sum_single_index
                  (by simp : ((0 : ℕ) : ℤ) * (2 - (deg a : ℤ)) = 0)]
                simp
              rw [hgen a β n ka, if_neg hne_cond]
            have hnonlinSum : (∑ t ∈ (Sfin a β n).filter
                (fun t => ¬∃ j, t = (0, Finsupp.single j 1)),
                (((((T a).coeff t.1).coeff t.2 *
                  (((TauCeti.NovikovSeries.single t.1 1) *
                    (((t.2.support.sort).map (fun j => V j ^ t.2 j)).prod)).coeff β).coeff n)).coeff ka)) = 0 := by
              apply Finset.sum_eq_zero
              intro t ht
              exact hnonlin a ka hweight_a t (Finset.mem_filter.mp ht).2
            have heq_a := heq a ka
            rw [hgen0, hnonlinSum, add_zero, hlin a ka] at heq_a
            rw [heq_a]
            apply Finset.sum_congr rfl
            intro j _
            by_cases hj : (2 : ℤ) ∣ ((deg a : ℤ) - (deg j : ℤ))
            · have hji : (2 : ℤ) ∣ ((deg j : ℤ) - (deg i : ℤ)) := by
                obtain ⟨x, hx⟩ := hj
                obtain ⟨y, hy⟩ := ha
                exact ⟨y - x, by linarith⟩
              have hUj : U j = (((V j).coeff β).coeff n).coeff
                  (k + ((deg j : ℤ) - (deg i : ℤ)) / 2) := by
                show (if (2 : ℤ) ∣ ((deg j : ℤ) - (deg i : ℤ)) then _ else 0) = _
                rw [if_pos hji]
              have hidx : ka - ((deg a : ℤ) - (deg j : ℤ)) / 2 =
                  k + ((deg j : ℤ) - (deg i : ℤ)) / 2 := by
                obtain ⟨x, hx⟩ := hj
                obtain ⟨y, hy⟩ := ha
                show (k + ((deg a : ℤ) - (deg i : ℤ)) / 2) -
                  ((deg a : ℤ) - (deg j : ℤ)) / 2 = k + ((deg j : ℤ) - (deg i : ℤ)) / 2
                omega
              rw [hUj, hidx]
            · rw [hM0 a j hj, zero_mul, zero_mul]
          · apply Finset.sum_eq_zero
            intro j _
            by_cases hj : (2 : ℤ) ∣ ((deg j : ℤ) - (deg i : ℤ))
            · have haj : ¬(2 : ℤ) ∣ ((deg a : ℤ) - (deg j : ℤ)) := by
                intro hdvd
                obtain ⟨x, hx⟩ := hdvd
                obtain ⟨y, hy⟩ := hj
                exact ha ⟨x + y, by linarith⟩
              rw [hM0 a j haj, zero_mul]
            · have hUj : U j = 0 := by
                show (if (2 : ℤ) ∣ ((deg j : ℤ) - (deg i : ℤ)) then _ else 0) = 0
                rw [if_neg hj]
              rw [hUj, mul_zero]
        have hU0 : U = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdetM hMU
        exact hUi (congrFun hU0 i)
  intro i β n k hodd hne
  exact key (rank β) (Finsupp.degree n) β n i k rfl rfl hodd hne

/-- Bidegree of every nonzero coefficient of the inverse in the common root. -/
@[blueprint "finite_slice_inverse_weights"]
theorem finiteSliceInverseWeights :
    ∀ (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Z[X.over,I])))
    (N : ℕ)
    [Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)]
    [instK : Fintype ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))]
    [orderK : LinearOrder ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))],
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : Smooth X.over.hom := X.smooth
    letI : IsProjective X.over.hom := X.projective
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : IsProper ((masterBlowupCentre X.over I).blowUpπ ≫
        (X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom) :=
      masterBlowup_blowUpπ_comp_hom_isProper X.over I
    letI : ModObj (Torus).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let A := Polynomial ℂ
    let H := BorelCohomologyRing F ℂ
    letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let J := Fin N ×ₗ ℕ
    let bulk (degree : Fin N → ℕ) (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let D := lat.2.1.1
    let s := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
    let stride : ℤ := (s : ℤ) / ((r : ℤ) - 1)
    let du : ℤ := if Even (r : ℤ) then -2 else -1
    let IX := Σ q, ιX q
    let IZ := Σ q, ιZ q
    let K := IX ⊕ (Σ q, Fin (r - 1) × ιZ q)
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let HT := OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ
    let c := actualSliceFamily X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension
      g h bX bZ
      (hUnitX.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _))
      (hUnitZ.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _))
    let columnDegree : K → ℕ
      | .inl i => i.1
      | .inr ⟨q, (l, _)⟩ => 2 * l.val + q + 2
    let column : K → H
      | .inl i => DirectSum.of _ i.1 (c.1 i.1 i.2)
      | .inr ⟨q, (l, i)⟩ => DirectSum.of _ (2 * l.val + q + 2) (c.2.1 q l i)
    let parity : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
    ∀ (b : Module.Basis (Fin N) A H) (one : Fin N) (degree : Fin N → ℕ),
      (hb1 : b one = 1) → (hbdeg : ∀ i k, k ≠ degree i → (b i) k = 0) →
      ∀ (P : MasterFourierParameterSpace X I r hr codimension g (bulk degree)),
        (hP : GeometricFourierUnitFactorization X I r hr codimension g N b one degree P) →
        ∀ (bXt : Module.Basis K ℂ HT),
          (∀ i, bXt i = DirectSum.of _ (columnDegree i)
            (ConcreteCategory.hom (kirwanMapXTilde h (columnDegree i))
              ((column i) (columnDegree i)))) →
          ∀ (ω : AmpleRealDivisorClass C[X.over,I].blowUp),
              let energy := masterEffectiveEnergy X.over I r hr codimension g
                (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ω
              let VSeries := TauCeti.NovikovSeries
                (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)))
                D energy
              let T := (finiteSliceNormalizedSeries X I r hr codimension g h bX bZ hUnitX hUnitZ N
                b one degree hb1 hbdeg P hP bXt ω).1
              let generator (i : K) : VSeries :=
                TauCeti.NovikovSeries.single 0 (TauCeti.SuperMvPowerSeries.X parity
                  (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) i)
              ∀ (V : K → VSeries),
                (∀ i k, (((V i).coeff 0).coeff 0).coeff k = 0) →
                (∀ i, NovikovSuperSubstitution parity energy V (T i) (generator i)) →
                (∀ i, NovikovSuperSubstitution parity energy T (V i) (generator i)) →
                ∀ i (β : D) (n : K →₀ ℕ) (k : ℤ),
                  (∀ j, Odd (columnDegree j) → n j ≤ 1) →
                  (((V i).coeff β).coeff n).coeff k ≠ 0 →
                  lat.1.2.2.2 β.val + du * (stride * k) +
                    n.sum (fun j m => (m : ℤ) * (2 - (columnDegree j : ℤ))) =
                    2 - (columnDegree i : ℤ) ∧
                  n.sum (fun j m => (m : ZMod 2) * (columnDegree j : ZMod 2)) =
                    (columnDegree i : ZMod 2) := by
  intro X I _ _ r hr codimension g h ιX ιZ bX bZ hUnitX hUnitZ N _ _ instK orderK
  intro F A H J bulk lat D s stride du IX IZ K Xt HT c columnDegree column parity
  intro b one degree hb1 hbdeg P hP bXt hbXt ω
  intro energy VSeries T generator V hzero hTV hVT
  have hr2 : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
  have hsval : (s : ℤ) = if Even (r : ℤ) then (r : ℤ) - 1 else 2 * ((r : ℤ) - 1) := by
    show ((ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℕ) : ℤ) = _
    unfold ramificationIndex
    split_ifs with he
    · show (((r : ℤ) - 1).toNat : ℤ) = (r : ℤ) - 1
      exact Int.toNat_of_nonneg (by omega)
    · show (((2 * ((r : ℤ) - 1))).toNat : ℤ) = 2 * ((r : ℤ) - 1)
      exact Int.toNat_of_nonneg (by omega)
  have hdu_stride : du * stride = -2 := by
    have hne : ((r : ℤ) - 1) ≠ 0 := by omega
    by_cases he : Even (r : ℤ)
    · have hdu : du = -2 := if_pos he
      have hstride : stride = 1 := by
        show (s : ℤ) / ((r : ℤ) - 1) = 1
        rw [hsval, if_pos he]
        exact Int.ediv_self hne
      simp [hdu, hstride]
    · have hdu : du = -1 := if_neg he
      have hstride : stride = 2 := by
        show (s : ℤ) / ((r : ℤ) - 1) = 2
        rw [hsval, if_neg he, mul_comm 2 ((r : ℤ) - 1)]
        exact Int.mul_ediv_cancel_left 2 hne
      simp [hdu, hstride]
  haveI : IsProper (X.over.left ↘ Spec (CommRingCat.of ℂ)) := by
    have hproj : IsProjective X.over.hom := inferInstance
    exact @IsProjective.isProper _ _ X.over.hom hproj
  have hlat_even : ∀ x, Even (lat.1.2.2.2 x) := by
    intro x
    show Even (2 * degreeOnNumericalQuotient _ _ x.1 + 4 * x.2 0 +
      2 * (r : ℤ) * x.2 1 + 2 * x.2 2)
    exact ⟨degreeOnNumericalQuotient _ _ x.1 + 2 * x.2 0 + (r : ℤ) * x.2 1 + x.2 2,
      by ring⟩
  have hlat_AExp : lat.1.2.2.2 (0, ![0, -1, 1]) = -2 * ((r : ℤ) - 1) := by
    show 2 * degreeOnNumericalQuotient _ _ (0 : _) + 4 * (![0, -1, 1] : Fin 3 → ℤ) 0 +
      2 * (r : ℤ) * (![0, -1, 1] : Fin 3 → ℤ) 1 + 2 * (![0, -1, 1] : Fin 3 → ℤ) 2 = _
    have hv2 : (![0, -1, 1] : Fin 3 → ℤ) 2 = 1 := rfl
    simp only [map_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, hv2]
    ring
  have h2z : (2 : ZMod 2) = 0 := by decide
  have hnegz : ∀ x : ZMod 2, -x = x := by decide
  have parity_of_weight : ∀ {i : K} {β : D} {n : K →₀ ℕ} {k : ℤ},
      lat.1.2.2.2 β.val + (-2) * k +
        n.sum (fun j m => (m : ℤ) * (2 - (columnDegree j : ℤ))) =
        2 - (columnDegree i : ℤ) →
      n.sum (fun j m => (m : ZMod 2) * (columnDegree j : ZMod 2)) =
        (columnDegree i : ZMod 2) := by
    intro i β n k hw
    have hsumcast : ((n.sum (fun j m => (m : ℤ) * (2 - (columnDegree j : ℤ))) : ℤ) :
        ZMod 2) =
        n.sum (fun j m => (m : ZMod 2) * (columnDegree j : ZMod 2)) := by
      simp only [Finsupp.sum, Int.cast_sum]
      apply Finset.sum_congr rfl
      intro j _
      push_cast
      rw [h2z, zero_sub, hnegz]
    have hcast := congrArg (fun z : ℤ => (z : ZMod 2)) hw
    simp only [Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_sub, Int.cast_ofNat] at hcast
    rw [hsumcast] at hcast
    have hlat0 : ((lat.1.2.2.2 β.val : ℤ) : ZMod 2) = 0 := by
      obtain ⟨c', hc'⟩ := hlat_even β.val
      rw [hc']
      push_cast
      have : ∀ x : ZMod 2, x + x = 0 := by decide
      exact this _
    rw [hlat0, h2z, zero_sub, hnegz] at hcast
    simpa using hcast
  have hTgrade : ∀ (i : K) (β : D) (n : K →₀ ℕ) (k : ℤ),
      (∀ j, Odd (columnDegree j) → n j ≤ 1) →
      (((T i).coeff β).coeff n).coeff k ≠ 0 →
      lat.1.2.2.2 β.val + (-2) * k +
        n.sum (fun j m => (m : ℤ) * (2 - (columnDegree j : ℤ))) =
        2 - (columnDegree i : ℤ) := by
    intro i β n k hodd hne
    classical
    have hnOS : TauCeti.OddSquarefree parity n := by
      rw [TauCeti.oddSquarefree_iff]
      intro j hj
      apply hodd
      cases j with
      | inl j =>
          have h1 : (j.1 : ZMod 2) = 1 := hj
          have hmod : j.1 % 2 = 1 := (ZMod.natCast_eq_natCast_iff' j.1 1 2).mp h1
          exact ⟨j.1 / 2, by show j.1 = 2 * (j.1 / 2) + 1; omega⟩
      | inr j =>
          obtain ⟨q, l, z⟩ := j
          have h1 : (q : ZMod 2) = 1 := hj
          have hmod : q % 2 = 1 := (ZMod.natCast_eq_natCast_iff' q 1 2).mp h1
          obtain ⟨c', hc'⟩ : Odd q := ⟨q / 2, by omega⟩
          exact ⟨l.val + c' + 1, by show 2 * l.val + q + 2 = 2 * (l.val + c' + 1) + 1; omega⟩
    have hform : ∀ (i : K) (β : D) (n : K →₀ ℕ) (k : ℤ),
        (((T i).coeff β).coeff n).coeff k =
          if ((r - 1 : ℕ) : ℤ) ∣ k then
            bXt.repr (finiteSliceBlowupMap X I r hr codimension g h bX bZ hUnitX hUnitZ N
              b degree P instK orderK (β.val + (k / ((r - 1 : ℕ) : ℤ)) • (0, ![0, -1, 1])) n) i
          else 0 :=
      (finiteSliceNormalizedSeries_coeff X I r hr codimension g h bX bZ hUnitX hUnitZ N
        b one degree hb1 hbdeg P hP bXt ω).1
    set cm : K → J →₀ ℂ := finiteSliceMasterCoordinates X I r hr codimension g h
      bX bZ hUnitX hUnitZ N b with hcm
    set linear : J → TauCeti.SuperMvPowerSeries parity (AlgHom.id ℂ ℂ) :=
      fun a => ∑ α, cm α a • TauCeti.SuperMvPowerSeries.X parity (AlgHom.id ℂ ℂ) α with hlinear
    have hBM : ∀ (l : _) (m : K →₀ ℕ),
        finiteSliceBlowupMap X I r hr codimension g h bX bZ hUnitX hUnitZ N
          b degree P instK orderK l m =
        finiteSliceRestrictionCoefficient parity cm (P.blowup.primary l) m := by
      intro l m
      exact congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun
        (finiteSliceBlowupMap_def X I r hr codimension g h bX bZ hUnitX hUnitZ N) b) degree) P)
        instK) orderK) l) m
    by_cases hdvd : ((r - 1 : ℕ) : ℤ) ∣ k
    · have hdvd' := hdvd
      obtain ⟨tt, htt⟩ := hdvd
      have htt_div : k / ((r - 1 : ℕ) : ℤ) = tt := by
        rw [htt]
        exact Int.mul_ediv_cancel_left tt
          (Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt (by omega : 1 < r)))
      have hne2 : bXt.repr (finiteSliceBlowupMap X I r hr codimension g h bX bZ hUnitX hUnitZ N
          b degree P instK orderK (β.val + tt • (0, ![0, -1, 1])) n) i ≠ 0 := by
        have htmp := hne
        rw [hform i β n k, if_pos hdvd', htt_div] at htmp
        exact htmp
      set l : _ := β.val + tt • (0, ![0, -1, 1]) with hl
      rw [hBM] at hne2
      set Sfin : Finset (J →₀ ℕ) := ((Finset.univ.biUnion (fun α => (cm α).support)).finsupp
        (fun _ => Finset.range (Finsupp.degree n + 1))).filter
        (fun m => Finsupp.degree m = Finsupp.degree n) with hS
      set cl : (J →₀ ℕ) → ℂ := fun m => (((m.support.sort).map
        (fun a => linear a ^ m a)).prod).coeff n with hcl
      have hne2' : bXt.repr (∑ m ∈ Sfin, cl m • P.blowup.primary l m) i ≠ 0 := by
        rw [finiteSliceRestrictionCoefficient_def] at hne2
        exact hne2
      have hsumrepr : ∀ (s : Finset (J →₀ ℕ)) (c : (J →₀ ℕ) → ℂ)
          (y : (J →₀ ℕ) → HT),
          bXt.repr (∑ m ∈ s, c m • y m) i = ∑ m ∈ s, c m * bXt.repr (y m) i := by
        intro s c y
        simp [map_sum, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
      rw [hsumrepr] at hne2'
      obtain ⟨msrc, hmsrcmem, htermne⟩ : ∃ m ∈ Sfin,
          cl m * bXt.repr (P.blowup.primary l m) i ≠ 0 := by
        by_contra hc
        push_neg at hc
        rw [Finset.sum_eq_zero hc] at hne2'
        exact hne2' rfl
      obtain ⟨hcne, hreprne⟩ := mul_ne_zero_iff.mp htermne
      set sortJ := msrc.support.sort with hsortJ
      have hcomp : (P.blowup.primary l msrc) (columnDegree i) ≠ 0 := by
        by_contra hz
        apply hreprne
        have hy : P.blowup.primary l msrc =
            ∑ q ∈ (P.blowup.primary l msrc).support,
              DirectSum.of _ q ((P.blowup.primary l msrc) q) :=
          (DirectSum.sum_support_of _).symm
        rw [hy, map_sum, Finsupp.finsetSum_apply]
        apply Finset.sum_eq_zero
        intro q _
        by_cases hq : q = columnDegree i
        · subst hq
          simp [hz]
        · exact gradedBasis_repr_of_ne bXt columnDegree (fun j => ⟨_, hbXt j⟩) q _ i
            (Ne.symm hq)
      have hprimary : (columnDegree i : ℤ) + lat.1.2.2.2 l +
          msrc.sum (fun a e => (e : ℤ) * bulk degree a) = 2 :=
        P.blowup.primary_degree l msrc (columnDegree i) hcomp
      obtain ⟨ns, hns_sum, hns⟩ := auxSuperListDecomp parity
        ((sortJ).map (fun a => linear a ^ msrc a)) hnOS hcne
      set e : Fin sortJ.length ≃ Fin ((sortJ).map (fun a => linear a ^ msrc a)).length :=
        finCongr (List.length_map _).symm with he
      have hns'_sum : (∑ t, ns (e t)) = n := by
        rw [Equiv.sum_comp]
        exact hns_sum
      have hns' : ∀ t, (((sortJ.map (fun a => linear a ^ msrc a)).get (e t)).coeff
          (ns (e t))) ≠ 0 := fun t => hns (e t)
      have hexp : ∀ t : Fin sortJ.length,
          ∃ ss : Fin (msrc (sortJ.get t)) → (K →₀ ℕ),
            (∑ s, ss s) = ns (e t) ∧
            ∀ s, (linear (sortJ.get t)).coeff (ss s) ≠ 0 := by
        intro t
        have ht : ((linear (sortJ.get t)) ^ (msrc (sortJ.get t))).coeff (ns (e t)) ≠ 0 := by
          have htmp := hns' t
          simp only [List.get_eq_getElem, List.getElem_map] at htmp
          exact htmp
        have htns : TauCeti.OddSquarefree parity (ns (e t)) := by
          by_contra hbad
          exact ht ((linear _ ^ _).coeff_eq_zero_of_not_oddSquarefree hbad)
        have ht2 : ((List.replicate (msrc (sortJ.get t))
            (linear (sortJ.get t))).prod).coeff (ns (e t)) ≠ 0 := by
          rwa [List.prod_replicate]
        obtain ⟨ss, hss_sum, hss⟩ := auxSuperListDecomp parity _ htns ht2
        refine ⟨fun s => ss ⟨s.1, by simpa using s.2⟩, ?_, fun s => ?_⟩
        · calc (∑ s : Fin (msrc (sortJ.get t)), ss ⟨s.1, by simpa using s.2⟩)
              = ∑ s, ss ((finCongr (List.length_replicate).symm) s) := rfl
            _ = ∑ s, ss s := Equiv.sum_comp _ _
            _ = ns (e t) := hss_sum
        · have hs := hss ⟨s.1, by simpa using s.2⟩
          simpa only [List.get_eq_getElem, List.getElem_replicate] using hs
      choose ss hss_sum hss using hexp
      have hexp2 : ∀ t s, ∃ α : K, ss t s = Finsupp.single α 1 ∧
          cm α (sortJ.get t) ≠ 0 := by
        intro t s
        have hne := hss t s
        rw [hlinear, auxSuperCoeffSum] at hne
        obtain ⟨α, -, hα⟩ : ∃ α ∈ Finset.univ,
            (cm α (sortJ.get t) •
              TauCeti.SuperMvPowerSeries.X parity (AlgHom.id ℂ ℂ) α).coeff (ss t s) ≠ 0 := by
          by_contra hc
          push_neg at hc
          rw [Finset.sum_eq_zero hc] at hne
          exact hne rfl
        rw [TauCeti.SuperMvPowerSeries.coeff_smul,
          TauCeti.SuperMvPowerSeries.coeff_X] at hα
        by_cases hss : ss t s = Finsupp.single α 1
        · refine ⟨α, hss, ?_⟩
          rw [if_pos hss] at hα
          simpa using hα
        · rw [if_neg hss] at hα
          simp at hα
      choose αof hαof_single hαof_cm using hexp2
      have hwadd : ∀ (j : K) (a b : ℕ), ((a + b : ℕ) : ℤ) * (2 - (columnDegree j : ℤ)) =
          ((a : ℤ) * (2 - (columnDegree j : ℤ))) +
            ((b : ℤ) * (2 - (columnDegree j : ℤ))) := by
        intro j a b
        push_cast
        ring
      have hw0 : ∀ j : K, ((0 : ℕ) : ℤ) * (2 - (columnDegree j : ℤ)) = 0 := by simp
      have hsum_n : n.sum (fun j m => (m : ℤ) * (2 - (columnDegree j : ℤ))) =
          ∑ t, ∑ s, (2 - (columnDegree (αof t s) : ℤ)) := by
        rw [← hns'_sum, (Finsupp.sum_finsetSum_index hw0 hwadd).symm]
        apply Finset.sum_congr rfl
        intro t _
        rw [← hss_sum t, (Finsupp.sum_finsetSum_index hw0 hwadd).symm]
        apply Finset.sum_congr rfl
        intro s _
        rw [hαof_single t s, Finsupp.sum_single_index (hw0 _)]
        simp
      have hbulk : ∀ t s, bulk degree (sortJ.get t) =
          2 - (columnDegree (αof t s) : ℤ) := by
        intro t s
        have hdeg : degree (sortJ.get t).1 + 2 * (sortJ.get t).2 =
            columnDegree (αof t s) :=
          finiteSliceMasterCoordinateDegree X I r hr codimension g h bX bZ
            hUnitX hUnitZ N b degree hbdeg (αof t s) (sortJ.get t) (hαof_cm t s)
        show 2 - (degree (sortJ.get t).1 : ℤ) -
          2 * ((sortJ.get t).2 : ℤ) = _
        omega
      have hsum_msrc : msrc.sum (fun a e => (e : ℤ) * bulk degree a) =
          ∑ t, ∑ s, (2 - (columnDegree (αof t s) : ℤ)) := by
        have h1 : ∀ t : Fin sortJ.length,
            (∑ s, (2 - (columnDegree (αof t s) : ℤ))) =
              (msrc (sortJ.get t) : ℤ) *
                bulk degree (sortJ.get t) := by
          intro t
          calc (∑ s, (2 - (columnDegree (αof t s) : ℤ)))
              = ∑ s, bulk degree (sortJ.get t) :=
                Finset.sum_congr rfl (fun s _ => (hbulk t s).symm)
            _ = (msrc (sortJ.get t) : ℤ) *
                bulk degree (sortJ.get t) := by
                simp [Finset.sum_const, nsmul_eq_mul]
        rw [Finset.sum_congr rfl (fun t _ => h1 t)]
        simp only [List.get_eq_getElem]
        rw [Fin.sum_univ_fun_getElem sortJ (fun a => (msrc a : ℤ) * bulk degree a), hsortJ]
        simp only [Finsupp.sum]
        rw [← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
      have hlatl : lat.1.2.2.2 l = lat.1.2.2.2 β.val - 2 * k := by
        have hcast : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
        have e1 : lat.1.2.2.2 l =
            lat.1.2.2.2 β.val + tt * (-2 * ((r : ℤ) - 1)) := by
          show lat.1.2.2.2 (β.val + tt • (0, ![0, -1, 1])) = _
          rw [map_add, map_zsmul, hlat_AExp, zsmul_eq_mul]
          simp only [Int.cast_id]
        have e2 : tt * (-2 * ((r : ℤ) - 1)) = -2 * (((r : ℤ) - 1) * tt) := by ring
        rw [e1, htt, hcast, e2]
        simp only [sub_eq_add_neg, neg_mul]
      have hw : lat.1.2.2.2 β.val + (-2) * k +
          n.sum (fun j m => (m : ℤ) * (2 - (columnDegree j : ℤ))) =
          2 - (columnDegree i : ℤ) := by
        calc lat.1.2.2.2 β.val + (-2) * k +
            n.sum (fun j m => (m : ℤ) * (2 - (columnDegree j : ℤ)))
            = lat.1.2.2.2 l + msrc.sum (fun a e => (e : ℤ) * bulk degree a) := by
              rw [hsum_n, ← hsum_msrc, hlatl]; ring
          _ = 2 - (columnDegree i : ℤ) := by omega
      exact hw
    · have htmp := hne
      rw [hform i β n k, if_neg hdvd] at htmp
      exact absurd htmp (by simp)
  classical
  have henergyAPI := masterEffectiveEnergy_pos_and_finite X.over I r hr codimension _ g ω
  have hpos : ∀ β : D, β ≠ 0 → 0 < energy β := henergyAPI.1
  have henergy_nonneg : ∀ β : D, 0 ≤ energy β := by
    intro β
    by_cases hβ : β = 0
    · rw [hβ, map_zero]
    · exact (hpos β hβ).le
  have hpar : ∀ j : K, Odd (columnDegree j) → parity j = 1 := by
    intro j hj
    cases j with
    | inl j =>
        obtain ⟨c', hc'⟩ := hj
        have hc'' : j.1 = 2 * c' + 1 := hc'
        show ((j.1 : ℕ) : ZMod 2) = 1
        rw [hc'']
        push_cast
        simp [h2z]
    | inr j =>
        obtain ⟨q, l, z⟩ := j
        have hq : Odd q := by
          obtain ⟨c', hc'⟩ := hj
          have hc'' : 2 * l.val + q + 2 = 2 * c' + 1 := hc'
          exact ⟨c' - l.val - 1, by omega⟩
        obtain ⟨c', hc'⟩ := hq
        show ((q : ℕ) : ZMod 2) = 1
        rw [hc']
        push_cast
        simp [h2z]
  have hwkey := auxKey D parity energy T V columnDegree
    ((lat.1.2.2.2).comp (AddSubmonoid.subtype D)) hpos henergyAPI.2 hpar hzero hTV
    hTgrade
  intro i β n k hodd hne
  have hw := hwkey i β n k hodd hne
  refine ⟨?_, ?_⟩
  · have h2 : du * (stride * k) = (-2) * k := by
      rw [← mul_assoc, hdu_stride]
    rw [h2]
    exact hw
  · exact parity_of_weight hw
end HodgeAtoms
