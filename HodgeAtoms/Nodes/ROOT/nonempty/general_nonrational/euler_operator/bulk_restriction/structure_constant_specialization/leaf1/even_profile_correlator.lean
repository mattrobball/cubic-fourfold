module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.bulk_correlator_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.bulk_restriction.structure_constant_specialization.leaf1.insertion_and_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.numerical_primary_correlator.api
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis
import Mathlib.Algebra.Group.Action.Sigma
import Mathlib.Algebra.Group.Action.Sum
import Mathlib.CategoryTheory.Sigma.Basic
import Mathlib.Data.Multiset.Interval
import Mathlib.Data.Sigma.Interval
import Mathlib.Data.Sum.Interval
public import Mathlib.GroupTheory.GroupAction.Embedding
import TauCeti.Topology.Separation.Sigma

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- The even retained bulk profile comparison for any injection of the
retained basis labels that preserves the unit label. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_operator.bulk_restriction.structure_constant_specialization.leaf1.even_profile_correlator.of_embedding"]
theorem structureConstantSpecializationLeaf1_even_profile_correlator_of_embedding
    (Y : SmoothProjectiveComplexVariety) (L m s : ℕ)
    (retained : Fin (s + 1) ↪ Fin (L + 1)) (hzero : retained 0 = 0)
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (DirectSum ℕ fun n => Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (deg : Fin (L + 1) → ℕ)
    (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (deg i) a)
    (hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over))))
    (k : {i : Fin (s + 1) // m < i.val} → ℕ)
    (hdeg : ∀ i : {i : Fin (s + 1) // m < i.val},
      deg (retained i.1) = 2 * k i)
    (i j l : Fin (L + 1)) (d : effectiveNumericalCurveClasses Y.over.hom)
    (J : Option {i : Fin (s + 1) // m < i.val} →₀ ℕ) :
    let I := Option {i : Fin (s + 1) // m < i.val}
    let srcProf : (I →₀ ℕ) → (Fin (L + 1) →₀ ℕ) := fun J =>
        Finsupp.mapDomain (fun i => match i with
          | none => 0
          | some t => retained t.1) J
    let Top : TopCat := TopCat.of (ComplexPoint Y.over)
    let HC : ℕ → Type := fun r =>
      ↥(Top.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)
    let toHC : (⨁ r : ℕ, Singular.Cohomology ℂ Top r) ≃ₗ[ℂ] (⨁ r : ℕ, HC r) :=
      complexBettiToTauCeti Top
    let γ : Fin (L + 1) → ⨁ r : ℕ, HC r := fun t => toHC ((quantumPoincareBasis Y φ).1 t)
    bulkCorrelatorCoefficient Y φ deg hφ i j l d (srcProf J) =
      restrictedProductCoefficient Y s m (fun t => γ (retained t)) d
        (γ i) (γ j) (γ l) J := by
  intro I srcProf Top HC toHC γ
  let emb : I → Fin (L + 1) := fun x =>
    match x with
    | none => 0
    | some t => retained t.1
  have hdeg0 : deg 0 = 0 := by
    obtain ⟨a, ha⟩ := hφ 0
    by_contra hne
    have hcomp := congrArg (fun z => z 0) (ha.symm.trans hunit)
    simp only [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hne)] at hcomp
    apply φ.ne_zero 0
    rw [hunit, ← hcomp, map_zero]
  have retained_ne_zero (i : {t : Fin (s + 1) // m < t.val}) : retained i.1 ≠ 0 := by
    intro h
    have hi : i.1 = 0 := retained.injective (h.trans hzero.symm)
    have hlt := i.2
    rw [hi] at hlt
    exact (Nat.not_lt_zero m) hlt
  have hemb_inj : Function.Injective emb := by
    rintro (_ | a) (_ | b) hab
    · rfl
    · exact (retained_ne_zero b hab.symm).elim
    · exact (retained_ne_zero a hab).elim
    · exact congrArg some (Subtype.ext (retained.injective hab))
  have hsrc : Finsupp.single 0 (J none) +
      ∑ t : {i : Fin (s + 1) // m < i.val},
        Finsupp.single (retained t.1) (J (some t)) = srcProf J := by
    change _ = Finsupp.mapDomain emb J
    rw [Finsupp.mapDomain, Finsupp.sum_fintype _ _ (fun _ => Finsupp.single_zero _),
      Fintype.sum_option]
  have hsrc_emb (x : I) : srcProf J (emb x) = J x :=
    Finsupp.mapDomain_apply_of_injective hemb_inj J x
  have heven : ∀ t : Fin (L + 1), srcProf J t ≠ 0 → Even (deg t) := by
    intro t ht
    by_cases hr : t ∈ Set.range emb
    · obtain ⟨x, rfl⟩ := hr
      cases x with
      | none => exact ⟨0, by simpa [emb] using hdeg0⟩
      | some u => exact ⟨k u, by simpa [emb, two_mul] using hdeg u⟩
    · exact absurd (Finsupp.mapDomain_of_notMem_range J t hr) ht
  have hinsert := structureConstantSpecializationLeaf1_insertion_and_unit Y L φ deg hφ hunit
  have hγ_eq : ∀ t : Fin (L + 1), bulkCorrelatorInsertion Y φ t = γ t := hinsert.1
  have hγ_hom : ∀ t : Fin (L + 1), ∃ c : HC (deg t), γ t = DirectSum.of HC (deg t) c := hinsert.2.1
  have hunit_eq : γ 0 = DirectSum.of HC 0 (Top.singularCohomologyZeroOne (k := ℂ)) := hinsert.2.2
  let n : ℕ := ∑ t : Fin (L + 1), srcProf J t
  let vars : List {i : Fin (s + 1) // m < i.val} :=
    (Finset.univ : Finset {i : Fin (s + 1) // m < i.val}).sort (· ≤ ·)
  let idxList : List (Fin (L + 1)) :=
    List.replicate (J none) 0 ++
      vars.flatMap (fun t => List.replicate (J (some t)) (retained t.1))
  have hidx_len : idxList.length = n := by
    have hsum_vars : (vars.map fun t => J (some t)).sum =
        ∑ t : {i : Fin (s + 1) // m < i.val}, J (some t) := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq]
      rfl
    have hlen1 : idxList.length = J none + ∑ t : {i : Fin (s + 1) // m < i.val}, J (some t) := by
      simp only [idxList, List.length_append, List.length_replicate, List.length_flatMap,
        hsum_vars]
    have hlen2 : n = J none + ∑ t : {i : Fin (s + 1) // m < i.val}, J (some t) := by
      change ∑ t : Fin (L + 1), srcProf J t = _
      rw [← hsrc]
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_finsetSum, Finset.sum_apply,
        Finset.sum_add_distrib, Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact hlen1.trans hlen2.symm
  let ℓ₀ : Fin n → Fin (L + 1) := fun a => idxList.get (a.cast hidx_len.symm)
  have hℓ₀_prof : bulkProfile ℓ₀ = (srcProf J : Fin (L + 1) → ℕ) := by
    have hlist_card : ∀ (xs : List (Fin (L + 1))) (t : Fin (L + 1)),
        (Finset.univ.filter (fun a : Fin xs.length => xs.get a = t)).card = xs.count t := by
      intro xs t
      induction xs with
      | nil => simp
      | cons x xs ih =>
        rw [Finset.card_filter]
        have hlen_c : (x :: xs).length = xs.length + 1 := rfl
        rw [show (∑ a : Fin (x :: xs).length, if (x :: xs).get a = t then 1 else 0) =
            ∑ a : Fin (xs.length + 1), if (x :: xs).get a = t then 1 else 0 from rfl,
          Fin.sum_univ_succ, ← Finset.card_filter]
        change (if x = t then 1 else 0) +
          (Finset.univ.filter (fun a : Fin xs.length => xs.get a = t)).card =
          List.count t (x :: xs)
        rw [ih, List.count_cons]
        by_cases hxt : x = t
        · subst hxt
          simp only [↓reduceIte, beq_self_eq_true]
          omega
        · simp only [hxt, ↓reduceIte, beq_iff_eq, zero_add, add_zero]
    funext t
    have hcard : bulkProfile ℓ₀ t = idxList.count t := by
      simp only [bulkProfile.eq_def]
      rw [← hlist_card idxList t]
      refine Finset.card_bij (fun a _ => a.cast hidx_len.symm)
        (fun a ha => by simpa [ℓ₀] using ha)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun b hb => ⟨b.cast hidx_len, by simpa [ℓ₀] using hb, Fin.ext rfl⟩)
    have hcount_flat : (vars.flatMap fun u =>
        List.replicate (J (some u)) (retained u.1)).count t =
        ∑ u : {i : Fin (s + 1) // m < i.val},
          Finsupp.single (retained u.1) (J (some u)) t := by
      have hflat_list : ∀ (us : List {i : Fin (s + 1) // m < i.val}),
          (us.flatMap fun u =>
            List.replicate (J (some u)) (retained u.1)).count t =
          (us.map fun u =>
            Finsupp.single (retained u.1) (J (some u)) t).sum := by
        intro us
        induction us with
        | nil => simp
        | cons u us ih =>
          simp only [List.flatMap_cons, List.count_append, List.count_replicate,
            List.map_cons, List.sum_cons, ih, Finsupp.single_apply, beq_iff_eq]
      rw [hflat_list, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq]
      rfl
    rw [hcard, ← hsrc]
    simp only [idxList, List.count_append, List.count_replicate, hcount_flat,
      Finsupp.coe_add, Pi.add_apply, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.single_apply, beq_iff_eq]
  have hperm_exists : ∀ ℓ : Fin n → Fin (L + 1), bulkProfile ℓ = (srcProf J : Fin (L + 1) → ℕ) →
      ∃ τ : Equiv.Perm (Fin n), ∀ a : Fin n, ℓ₀ (τ a) = ℓ a := by
    intro ℓ hℓ
    have hfib : ∀ t : Fin (L + 1),
        Fintype.card {a : Fin n // ℓ a = t} = Fintype.card {a : Fin n // ℓ₀ a = t} := by
      intro t
      simp only [Fintype.card_subtype]
      exact (congrFun hℓ t).trans (congrFun hℓ₀_prof t).symm
    let τ : Equiv.Perm (Fin n) :=
      (Equiv.sigmaFiberEquiv ℓ).symm.trans
        ((Equiv.sigmaCongrRight fun t => Fintype.equivOfCardEq (hfib t)).trans
          (Equiv.sigmaFiberEquiv ℓ₀))
    refine ⟨τ, fun a => ?_⟩
    exact (Fintype.equivOfCardEq (hfib (ℓ a)) ⟨a, rfl⟩).2
  have hcorr_eq : ∀ ℓ : Fin n → Fin (L + 1), bulkProfile ℓ = (srcProf J : Fin (L + 1) → ℕ) →
      numericalPrimaryCorrelator Y (3 + n) d
        (Fin.append ![γ i, γ j, γ l] (fun a => γ (ℓ a))) =
      numericalPrimaryCorrelator Y (3 + n) d
        (Fin.append ![γ i, γ j, γ l] (fun a => γ (ℓ₀ a))) := by
    intro ℓ hℓ
    obtain ⟨τ, hτ⟩ := hperm_exists ℓ hℓ
    let σ : Equiv.Perm (Fin (3 + n)) :=
      finSumFinEquiv.symm.trans
        ((Equiv.sumCongr (Equiv.refl (Fin 3)) τ).trans finSumFinEquiv)
    have hσ_left : ∀ r : Fin 3, σ (Fin.castAdd n r) = Fin.castAdd n r := by
      intro r
      simp [σ]
    have hσ_right : ∀ a : Fin n, σ (Fin.natAdd 3 a) = Fin.natAdd 3 (τ a) := by
      intro a
      simp [σ]
    let D : Fin (3 + n) → ℕ := Fin.append ![deg i, deg j, deg l] (fun a => deg (ℓ₀ a))
    have hD_app : ∀ x : Fin (3 + n), ∃ c : HC (D x),
        Fin.append ![γ i, γ j, γ l] (fun a => γ (ℓ₀ a)) x = DirectSum.of HC (D x) c := by
      intro x
      refine Fin.addCases (fun r => ?_) (fun a => ?_) x
      · have hDl : D (Fin.castAdd n r) = ![deg i, deg j, deg l] r := Fin.append_left _ _ r
        rw [hDl, Fin.append_left]
        fin_cases r
        · exact hγ_hom i
        · exact hγ_hom j
        · exact hγ_hom l
      · have hDr : D (Fin.natAdd 3 a) = deg (ℓ₀ a) := Fin.append_right _ _ a
        rw [hDr, Fin.append_right]
        exact hγ_hom (ℓ₀ a)
    choose g hg_app using hD_app
    have hg_σ : ∀ x : Fin (3 + n),
        DirectSum.of HC (D (σ x)) (g (σ x)) =
          Fin.append ![γ i, γ j, γ l] (fun a => γ (ℓ a)) x := by
      intro x
      rw [← hg_app (σ x)]
      refine Fin.addCases (fun r => ?_) (fun a => ?_) x
      · rw [hσ_left]
        simp
      · rw [hσ_right]
        simp [hτ]
    have hkoszul : bulkKoszulSign (fun x => (D x : ℤ)) σ = 1 := by
      rw [bulkKoszulSign.eq_def]
      have hzero : (∑ a : Fin (3 + n), ∑ b : Fin (3 + n),
          if a < b ∧ Odd (D (σ a) : ℤ) ∧ Odd (D (σ b) : ℤ) ∧ σ b < σ a then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
        split_ifs with hcond
        · exfalso
          rcases hcond with ⟨hab, ha_odd, _, hba⟩
          by_cases ha3 : a.val < 3
          · have hσa : σ a = a := by
              have : a = Fin.castAdd n ⟨a.val, ha3⟩ := Fin.ext rfl
              rw [this, hσ_left]
            by_cases hb3 : b.val < 3
            · have hσb : σ b = b := by
                have : b = Fin.castAdd n ⟨b.val, hb3⟩ := Fin.ext rfl
                rw [this, hσ_left]
              rw [hσa, hσb] at hba
              exact lt_asymm hab hba
            · have hb_eq : b = Fin.natAdd 3 ⟨b.val - 3, by omega⟩ := Fin.ext (by simp; omega)
              rw [hb_eq, hσ_right, hσa] at hba
              have : (Fin.natAdd 3 (τ ⟨b.val - 3, by omega⟩)).val < a.val := hba
              simp at this
              omega
          · have ha_eq : a = Fin.natAdd 3 ⟨a.val - 3, by omega⟩ := Fin.ext (by simp; omega)
            rw [ha_eq, hσ_right] at ha_odd
            simp only [D, Fin.append_right] at ha_odd
            have hne : srcProf J (ℓ₀ (τ ⟨a.val - 3, by omega⟩)) ≠ 0 := by
              rw [← hℓ₀_prof, bulkProfile.eq_def]
              exact (Finset.card_pos.mpr ⟨τ ⟨a.val - 3, by omega⟩, by simp⟩).ne'
            exact (Int.not_odd_iff_even.mpr (by exact_mod_cast heven _ hne)) ha_odd
        · rfl
      rw [hzero, pow_zero]
    let finite := representedStableMapHomologyClasses_finite Y d
    simp only [numericalPrimaryCorrelator_eq_sum Y (3 + n) d finite.toFinset
      (fun β => Set.Finite.mem_toFinset finite)]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [show Fin.append ![γ i, γ j, γ l] (fun a => γ (ℓ a)) =
          fun x => DirectSum.of HC (D (σ x)) (g (σ x)) from funext fun x => (hg_σ x).symm,
        show Fin.append ![γ i, γ j, γ l] (fun a => γ (ℓ₀ a)) =
          fun x => DirectSum.of HC (D x) (g x) from funext hg_app]
    have hms := (marking_symmetry Y (3 + n) β σ).2.1 D g
    rw [hkoszul] at hms
    simpa only [Int.cast_one, one_mul] using hms
  let S_prof : Finset (Fin n → Fin (L + 1)) :=
    Finset.univ.filter (fun ℓ : Fin n → Fin (L + 1) =>
      bulkProfile ℓ = (srcProf J : Fin (L + 1) → ℕ))
  have hlhs : bulkCorrelatorCoefficient Y φ deg hφ i j l d (srcProf J) =
      (S_prof.card : ℂ) *
        (numericalPrimaryCorrelator Y (3 + n) d
          (Fin.append ![γ i, γ j, γ l] (fun a => γ (ℓ₀ a))) / (n.factorial : ℂ)) := by
    rw [bulkCorrelatorCoefficient.eq_def, bulkCoefficient.eq_def]
    have hterm : ∀ ℓ ∈ S_prof,
        ((((-1 : ℤˣ) ^ (∑ a : Fin n, deg (ℓ a) *
            (deg i + deg j + deg l + ∑ b ∈ Finset.univ.filter (· < a), deg (ℓ b))) : ℤˣ) : ℤ) : ℂ) *
          (bulkKoszulSign (fun t => (deg t : ℤ)) ℓ : ℂ) *
          numericalPrimaryCorrelator Y (3 + n) d
            (Fin.append ![bulkCorrelatorInsertion Y φ i, bulkCorrelatorInsertion Y φ j,
              bulkCorrelatorInsertion Y φ l] (fun a => bulkCorrelatorInsertion Y φ (ℓ a))) /
          (n.factorial : ℂ) =
        numericalPrimaryCorrelator Y (3 + n) d
          (Fin.append ![γ i, γ j, γ l] (fun a => γ (ℓ₀ a))) / (n.factorial : ℂ) := by
      intro ℓ hℓ
      have hℓp : bulkProfile ℓ = (srcProf J : Fin (L + 1) → ℕ) := (Finset.mem_filter.mp hℓ).2
      have hℓ_even : ∀ a : Fin n, Even (deg (ℓ a)) := fun a =>
        heven (ℓ a) (by
          rw [← hℓp, bulkProfile.eq_def]
          exact (Finset.card_pos.mpr ⟨a, by simp⟩).ne')
      have hε : (-1 : ℤˣ) ^ (∑ a : Fin n, deg (ℓ a) *
          (deg i + deg j + deg l + ∑ b ∈ Finset.univ.filter (· < a), deg (ℓ b))) = 1 := by
        have hev_sum : Even (∑ a : Fin n, deg (ℓ a) *
            (deg i + deg j + deg l + ∑ b ∈ Finset.univ.filter (· < a), deg (ℓ b))) :=
          Finset.even_sum _ fun a _ => (hℓ_even a).mul_right _
        exact hev_sum.neg_one_pow
      have hk : bulkKoszulSign (fun t => (deg t : ℤ)) ℓ = 1 := by
        rw [bulkKoszulSign.eq_def]
        have h0 : (∑ a : Fin n, ∑ b : Fin n,
            if a < b ∧ Odd (deg (ℓ a) : ℤ) ∧ Odd (deg (ℓ b) : ℤ) ∧ ℓ b < ℓ a then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
          split_ifs with hcond
          · exact absurd hcond.2.1 (Int.not_odd_iff_even.mpr (by exact_mod_cast hℓ_even a))
          · rfl
        rw [h0, pow_zero]
      rw [hε, hk]
      simp only [Units.val_one, Int.cast_one, one_mul]
      have happ : Fin.append ![bulkCorrelatorInsertion Y φ i, bulkCorrelatorInsertion Y φ j,
          bulkCorrelatorInsertion Y φ l] (fun a => bulkCorrelatorInsertion Y φ (ℓ a)) =
          Fin.append ![γ i, γ j, γ l] (fun a => γ (ℓ a)) := by
        funext x
        refine Fin.addCases (fun r => ?_) (fun a => ?_) x
        · fin_cases r <;> simp [hγ_eq]
        · simp [hγ_eq]
      rw [happ, hcorr_eq ℓ hℓp]
    calc
      ∑ ℓ ∈ S_prof, _ =
          ∑ _ℓ ∈ S_prof,
            numericalPrimaryCorrelator Y (3 + n) d
              (Fin.append ![γ i, γ j, γ l] (fun a => γ (ℓ₀ a))) / (n.factorial : ℂ) :=
        Finset.sum_congr rfl hterm
      _ = (S_prof.card : ℂ) *
            (numericalPrimaryCorrelator Y (3 + n) d
              (Fin.append ![γ i, γ j, γ l] (fun a => γ (ℓ₀ a))) / (n.factorial : ℂ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_mult : S_prof.card * (∏ t : Fin (L + 1), (srcProf J t).factorial) = n.factorial := by
    have hbij : Fintype.card (Equiv.Perm (Fin n)) =
        ∑ ℓ ∈ S_prof, (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => ℓ₀ ∘ π = ℓ)).card := by
      rw [← Finset.card_univ]
      refine Finset.card_eq_sum_card_fiberwise (f := fun π : Equiv.Perm (Fin n) => ℓ₀ ∘ π) ?_
      intro π _
      simp only [Finset.mem_coe, S_prof, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hℓ₀_prof]
      funext t
      simp only [bulkProfile.eq_def]
      refine Finset.card_bij (fun a _ => π a) (fun a ha => ?_)
        (fun _ _ _ _ h => π.injective h) (fun b hb => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at ha ⊢
        exact ha
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        exact ⟨π.symm b, by simp [Function.comp_apply, hb], π.apply_symm_apply b⟩
    have hstab_card : (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ℓ₀ ∘ σ = ℓ₀)).card =
        ∏ t : Fin (L + 1), (srcProf J t).factorial := by
      rw [← Fintype.card_subtype]
      let eStab : {σ : Equiv.Perm (Fin n) // ℓ₀ ∘ σ = ℓ₀} ≃
          (∀ t : Fin (L + 1), Equiv.Perm {a : Fin n // ℓ₀ a = t}) :=
        { toFun := fun ⟨σ, hσ⟩ t =>
            { toFun := fun ⟨a, ha⟩ => ⟨σ a, (congrFun hσ a).trans ha⟩
              invFun := fun ⟨a, ha⟩ => ⟨σ.symm a, by
                have h1 := congrFun hσ (σ.symm a)
                simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1
                exact h1.symm.trans ha⟩
              left_inv := fun ⟨a, _⟩ => Subtype.ext (σ.symm_apply_apply a)
              right_inv := fun ⟨a, _⟩ => Subtype.ext (σ.apply_symm_apply a) }
          invFun := fun g =>
            ⟨(Equiv.sigmaFiberEquiv ℓ₀).symm.trans
              ((Equiv.sigmaCongrRight g).trans (Equiv.sigmaFiberEquiv ℓ₀)), by
              funext a
              exact (g (ℓ₀ a) ⟨a, rfl⟩).2⟩
          left_inv := fun ⟨σ, hσ⟩ => by
            apply Subtype.ext
            ext a
            rfl
          right_inv := fun g => by
            funext t
            ext ⟨a, ha⟩
            subst ha
            rfl }
      rw [Fintype.card_congr eStab, Fintype.card_pi]
      refine Finset.prod_congr rfl fun t _ => ?_
      rw [Fintype.card_perm, Fintype.card_subtype]
      exact congrArg Nat.factorial (congrFun hℓ₀_prof t)
    have hfib_card : ∀ ℓ ∈ S_prof,
        (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => ℓ₀ ∘ π = ℓ)).card =
          ∏ t : Fin (L + 1), (srcProf J t).factorial := by
      intro ℓ hℓ
      obtain ⟨τ, hτ⟩ := hperm_exists ℓ (Finset.mem_filter.mp hℓ).2
      rw [← hstab_card]
      refine Finset.card_bij (fun π _ => τ.symm.trans π) (fun π hπ => ?_)
        (fun π₁ _ π₂ _ h => ?_) (fun σ hσ => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
        funext a
        simp only [Function.comp_apply, Equiv.trans_apply]
        have h1 := congrFun hπ (τ.symm a)
        simp only [Function.comp_apply] at h1
        rw [h1, ← hτ (τ.symm a), τ.apply_symm_apply]
      · apply Equiv.ext
        intro a
        have h1 := congrFun (congrArg DFunLike.coe h) (τ a)
        simpa [Equiv.trans_apply] using h1
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        refine ⟨τ.trans σ, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          funext a
          simp only [Function.comp_apply, Equiv.trans_apply]
          exact (congrFun hσ (τ a)).trans (hτ a)
        · ext a
          simp
    rw [Fintype.card_perm, Fintype.card_fin] at hbij
    rw [hbij, Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul]
  have hprod_eq : (∏ t : Fin (L + 1), (srcProf J t).factorial) =
      J.prod (fun _ c => c.factorial) := by
    rw [Finsupp.prod_fintype _ _ (fun _ => Nat.factorial_zero)]
    have hrange : (∏ t : Fin (L + 1), (srcProf J t).factorial) =
        ∏ t ∈ Finset.univ.image emb, (srcProf J t).factorial := by
      symm
      refine Finset.prod_subset (Finset.subset_univ _) fun t _ ht => ?_
      have hnot : t ∉ Set.range emb := by
        rintro ⟨x, rfl⟩
        exact ht (Finset.mem_image_of_mem emb (Finset.mem_univ x))
      rw [Finsupp.mapDomain_of_notMem_range J t hnot, Nat.factorial_zero]
    rw [hrange, Finset.prod_image (fun a _ b _ h => hemb_inj h)]
    exact Finset.prod_congr rfl fun x _ => congrArg Nat.factorial (hsrc_emb x)
  have hcorr_rhs :
      numericalPrimaryCorrelator Y (3 + n) d
        (Fin.append ![γ i, γ j, γ l] (fun a => γ (ℓ₀ a))) =
      (let blocks := List.replicate (J none) (DirectSum.of HC 0 (Top.singularCohomologyZeroOne (k := ℂ))) ++
          vars.flatMap (fun t => List.replicate (J (some t))
            (γ (retained t.1)))
       numericalPrimaryCorrelator Y (3 + blocks.length) d
        (Fin.append ![γ i, γ j, γ l] blocks.get)) := by
    dsimp only []
    let blocks := List.replicate (J none) (DirectSum.of HC 0 (Top.singularCohomologyZeroOne (k := ℂ))) ++
        vars.flatMap (fun t => List.replicate (J (some t))
          (γ (retained t.1)))
    have hblocks_eq : blocks = idxList.map γ := by
      simp only [blocks, idxList, List.map_append, List.map_replicate, List.map_flatMap, hunit_eq]
    have hblen : blocks.length = n := by rw [hblocks_eq, List.length_map, hidx_len]
    have hgen : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂)
        (v₁ : Fin m₁ → ⨁ r : ℕ, HC r) (v₂ : Fin m₂ → ⨁ r : ℕ, HC r),
        (∀ a : Fin m₁, v₁ a = v₂ (a.cast hm)) →
        numericalPrimaryCorrelator Y (3 + m₁) d (Fin.append ![γ i, γ j, γ l] v₁) =
          numericalPrimaryCorrelator Y (3 + m₂) d (Fin.append ![γ i, γ j, γ l] v₂) := by
      rintro m₁ _ rfl v₁ v₂ hv
      congr 1
      funext x
      refine Fin.addCases (fun _ => by simp) (fun a => by simp [hv a]) x
    have hlist_get_congr : ∀ (xs ys : List (⨁ r : ℕ, HC r)) (hxy : xs = ys)
        (p : ℕ) (hp1 : p < xs.length) (hp2 : p < ys.length),
        xs.get ⟨p, hp1⟩ = ys.get ⟨p, hp2⟩ := by
      rintro xs _ rfl p hp1 hp2
      rfl
    refine hgen n blocks.length hblen.symm (fun a => γ (ℓ₀ a)) blocks.get fun a => ?_
    have h1 : blocks.get (a.cast hblen.symm) =
        (idxList.map γ).get ⟨a.val, by rw [List.length_map, hidx_len]; exact a.isLt⟩ :=
      hlist_get_congr blocks (idxList.map γ) hblocks_eq a.val _ _
    rw [h1, List.get_eq_getElem, List.getElem_map]
    rfl
  rw [hlhs, hcorr_rhs]
  change (S_prof.card : ℂ) * _ = _
  rw [restrictedProductCoefficient.eq_def]
  dsimp only []
  have hn_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hp_ne : ((J.prod fun _ c => c.factorial : ℕ) : ℂ) ≠ 0 := by
    rw [← hprod_eq]
    exact Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun t _ => Nat.factorial_ne_zero _)
  have hcard_C : (S_prof.card : ℂ) * ((J.prod fun _ c => c.factorial : ℕ) : ℂ) =
      (n.factorial : ℂ) := by
    rw [← hprod_eq]
    exact_mod_cast hcard_mult
  field_simp [hn_ne, hp_ne]
  rw [mul_right_comm, hcard_C]

/-- For an even retained multiplicity profile `J`, the full bulk correlator coefficient at the
pushed-forward profile `srcProf J` equals `restrictedProductCoefficient` at `J`. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_operator.bulk_restriction.structure_constant_specialization.leaf1.even_profile_correlator"]
theorem structureConstantSpecializationLeaf1_even_profile_correlator
    (Y : SmoothProjectiveComplexVariety) (L m s : ℕ) (hsL : s ≤ L)
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (DirectSum ℕ fun n => Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (deg : Fin (L + 1) → ℕ)
    (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (deg i) a)
    (hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over))))
    (k : {i : Fin (s + 1) // m < i.val} → ℕ)
    (hdeg : ∀ i : {i : Fin (s + 1) // m < i.val},
      deg (Fin.castLE (Nat.succ_le_succ hsL) i.1) = 2 * k i)
    (i j l : Fin (L + 1)) (d : effectiveNumericalCurveClasses Y.over.hom)
    (J : Option {i : Fin (s + 1) // m < i.val} →₀ ℕ) :
    let I := Option {i : Fin (s + 1) // m < i.val}
    let srcProf : (I →₀ ℕ) → (Fin (L + 1) →₀ ℕ) := fun J =>
        Finsupp.mapDomain (fun i => match i with
          | none => 0
          | some t => Fin.castLE (Nat.succ_le_succ hsL) t.1) J
    let Top : TopCat := TopCat.of (ComplexPoint Y.over)
    let HC : ℕ → Type := fun r =>
      ↥(Top.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)
    let toHC : (⨁ r : ℕ, Singular.Cohomology ℂ Top r) ≃ₗ[ℂ] (⨁ r : ℕ, HC r) :=
      complexBettiToTauCeti Top
    let γ : Fin (L + 1) → ⨁ r : ℕ, HC r := fun t => toHC ((quantumPoincareBasis Y φ).1 t)
    bulkCorrelatorCoefficient Y φ deg hφ i j l d (srcProf J) =
      restrictedProductCoefficient Y s m (fun t => γ (Fin.castLE (Nat.succ_le_succ hsL) t)) d
        (γ i) (γ j) (γ l) J := by
  exact structureConstantSpecializationLeaf1_even_profile_correlator_of_embedding
    Y L m s ⟨Fin.castLE (Nat.succ_le_succ hsL), Fin.castLE_injective _⟩
    (Fin.ext rfl) φ deg hφ hunit k hdeg i j l d J

end HodgeAtoms
