module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.numerical_primary_correlator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.numerical_primary_correlator.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.numerical_primary_correlator.perm_homogeneous
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.degree_zero_primary_vanishing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.reduced_structure_constants.bulk_correlator_coefficient_divisor.numerical_pairing_represented

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped Classical DirectSum

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

/-- The numerical primary correlator with one divisor insertion equals the pairing times
the numerical primary correlator without that insertion (for at least four markings). -/
theorem numericalPrimaryCorrelator_divisor
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) (N : ℕ)
    [SmoothOfRelativeDimension N Y.over.hom]
    [IsLocallyNoetherian Y.over.left]
    [LocallyOfFiniteType (Y.over.left ↘ Spec (CommRingCat.of ℂ))]
    [T2Space (ComplexPoint Y.over)]
    [SecondCountableTopology (ComplexPoint Y.over)]
    (n : ℕ) (hn : 3 ≤ n)
    (d : effectiveNumericalCurveClasses Y.over.hom)
    (δ : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2))
    (r : Fin n → ℕ)
    (c : ∀ i, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (r i))) :
    let H : ℕ → Type := fun k => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)
    let pair := (numericalPairing Y.over N).2.choose
    numericalPrimaryCorrelator Y (n + 1) d
        (Fin.snoc (fun i => DirectSum.of H (r i) (c i)) (DirectSum.lof ℂ ℕ H 2 δ)) =
      pair δ d.1 * numericalPrimaryCorrelator Y n d (fun i => DirectSum.of H (r i) (c i)) := by
  intro H pair
  classical
  let X : TopCat.{0} := TopCat.of (ComplexPoint Y.over)
  have hAperm : ∀ {m : ℕ} (ρ : Fin m → ℕ)
      (a : ∀ i, ↥(X.singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (ρ i)))
      (σ : Equiv.Perm (Fin m)),
      numericalPrimaryCorrelator Y m d
          (fun i => DirectSum.of H (ρ (σ i)) (a (σ i))) =
        (bulkKoszulSign (fun i => (ρ i : ℤ)) σ : ℂ) *
          numericalPrimaryCorrelator Y m d (fun i => DirectSum.of H (ρ i) (a i)) := by
    intro m ρ a σ
    exact numericalPrimaryCorrelator_perm_homogeneous Y m d σ ρ a
  have hκperm_even : ∀ {m : ℕ} (q : Fin m → ℤ) (σ : Equiv.Perm (Fin m)),
      (∀ a b, a < b → σ b < σ a → Even (q (σ a)) ∨ Even (q (σ b))) → bulkKoszulSign q σ = 1 := by
    intro m q σ h
    rw [bulkKoszulSign_pow_eq]
    have hzero : (∑ a : Fin m, ∑ b : Fin m,
        if a < b ∧ Odd (q (σ a)) ∧ Odd (q (σ b)) ∧ σ b < σ a then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      by_cases hab : a < b ∧ σ b < σ a
      · rcases hab with ⟨hab1, hab2⟩
        rcases h a b hab1 hab2 with hq | hq
        · rw [ite_eq_right (fun hc => Int.not_odd_iff_even.mpr hq hc.2.1)]
        · rw [ite_eq_right (fun hc => Int.not_odd_iff_even.mpr hq hc.2.2.1)]
      · rw [ite_eq_right (fun hc => hab ⟨hc.1, hc.2.2.2⟩)]
    rw [hzero, pow_zero]
  have hAdiv : ∀ (m : ℕ) (hm : 3 ≤ m) (δ' : H 2) (r' : Fin m → ℕ)
      (c' : ∀ i, H (r' i)),
      numericalPrimaryCorrelator Y (m + 1) d
        (Fin.snoc (fun i => DirectSum.of H (r' i) (c' i))
          (DirectSum.lof ℂ ℕ H 2 δ')) =
      pair δ' d.1 * numericalPrimaryCorrelator Y m d
        (fun i => DirectSum.of H (r' i) (c' i)) := by
    intro m hm δ' r' c'
    let Cse : Fin (m + 1) → ⨁ t : ℕ, H t :=
      Fin.cases (DirectSum.lof ℂ ℕ H 2 δ') (fun i => DirectSum.of H (r' i) (c' i))
    let Fam : Fin (m + 1) → ⨁ t : ℕ, H t :=
      Fin.snoc (fun i => DirectSum.of H (r' i) (c' i)) (DirectSum.lof ℂ ℕ H 2 δ')
    let rC : Fin (m + 1) → ℕ := Fin.cases 2 r'
    have hrC_zero : rC 0 = 2 := rfl
    have hrC_succ : ∀ i : Fin m, rC i.succ = r' i := fun i => rfl
    have hFam_eq : Fam = fun i => Cse (finRotate (m + 1) i) := by
      rw [show Fam = Fin.snoc (fun i => DirectSum.of H (r' i) (c' i))
        (DirectSum.lof ℂ ℕ H 2 δ') from rfl, Fin.snoc_eq_cons_rotate]
      rfl
    have hκrot : bulkKoszulSign (fun i => (rC i : ℤ)) (finRotate (m + 1)) = 1 := by
      refine hκperm_even _ _ ?_
      intro a b hab hba
      have hb : b = Fin.last m := by
        by_contra hb
        have hblt : b < Fin.last m := lt_of_le_of_ne (Fin.le_last b) hb
        have halt : a < Fin.last m := lt_trans hab hblt
        have h1 : (finRotate (m + 1) b : ℕ) = (b : ℕ) + 1 := by
          rw [coe_finRotate, if_neg hb]
        have h2 : (finRotate (m + 1) a : ℕ) = (a : ℕ) + 1 := by
          rw [coe_finRotate, if_neg (Fin.ne_of_lt halt)]
        have hv := hba
        rw [Fin.lt_def, h1, h2] at hv
        omega
      rw [hb]
      right
      rw [show finRotate (m + 1) (Fin.last m) = 0 from finRotate_last]
      show Even ((rC 0 : ℤ))
      rw [hrC_zero]
      exact ⟨1, by norm_num⟩
    have hof : ∀ (k : ℕ) (y : H k), DirectSum.of H k y =
        DirectSum.of H k (DirectSum.component ℂ ℕ H k (DirectSum.of H k y)) := by
      intro k y
      congr 1
      exact (DirectSum.of_eq_same k y).symm
    have hCse_hom : ∀ i, Cse i =
        DirectSum.of H (rC i) (DirectSum.component ℂ ℕ H (rC i) (Cse i)) := by
      intro i
      refine Fin.cases ?_ ?_ i
      · show DirectSum.lof ℂ ℕ H 2 δ' = _
        rw [hrC_zero, DirectSum.lof_eq_of]
        exact hof 2 δ'
      · intro j
        rw [hrC_succ]
        exact hof (r' j) (c' j)
    have hperm : numericalPrimaryCorrelator Y (m + 1) d Fam =
        numericalPrimaryCorrelator Y (m + 1) d Cse := by
      have h := hAperm (m := m + 1) (ρ := rC)
        (a := fun i => DirectSum.component ℂ ℕ H (rC i) (Cse i))
        (σ := finRotate (m + 1))
      rw [hκrot] at h
      simp only [Int.cast_one, one_mul] at h
      have h1 : (fun i => DirectSum.of H (rC i)
          (DirectSum.component ℂ ℕ H (rC i) (Cse i))) = Cse :=
        funext fun i => (hCse_hom i).symm
      have h2 : (fun i => DirectSum.of H (rC (finRotate (m + 1) i))
          (DirectSum.component ℂ ℕ H (rC (finRotate (m + 1) i))
            (Cse (finRotate (m + 1) i)))) = Fam := by
        funext i
        exact (hCse_hom (finRotate (m + 1) i)).symm.trans (congrFun hFam_eq.symm i)
      rw [h2, h1] at h
      exact h
    have hsum : numericalPrimaryCorrelator Y (m + 1) d Cse =
        (pair δ' d.1 : ℂ) * numericalPrimaryCorrelator Y m d
          (fun i => DirectSum.of H (r' i) (c' i)) := by
      let s := (representedStableMapHomologyClasses_finite Y d).toFinset
      have hs : ∀ β, β ∈ s ↔ β ∈ representedStableMapHomologyClasses Y.over d :=
        fun β => Set.Finite.mem_toFinset _
      rw [numericalPrimaryCorrelator_eq_sum Y (m + 1) d s hs Cse,
        numericalPrimaryCorrelator_eq_sum Y m d s hs
          (fun i => DirectSum.of H (r' i) (c' i)),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun β hβ => ?_
      have hβ' := (hs β).1 hβ
      by_cases hβ0 : β = 0
      · subst hβ0
        have hleft : primaryCorrelator Y (m + 1) 0 Cse = 0 := by
          have h02 : primaryCorrelator Y (m + 1)
              (0 : AlgebraicTopology.Singular.IntegralSingularHomology 2
                (ComplexPoint Y.over)) = 0 :=
            ((degree_zero_primary_vanishing Y (m + 1) A hA 0 (by omega)) (by simp)).2
          have happ := congrArg (fun f => f Cse) h02
          simpa using happ
        have hright : (pair δ' d.1 : ℂ) = 0 := by
          have h := numericalPairing_represented_singularKronecker Y.over N d δ' 0 hβ'
          change ((numericalPairing Y.over N).2.choose) δ' d.1 = 0
          simpa using h.symm
        rw [hleft, hright, zero_mul]
      · rw [show Cse = Fin.cases (DirectSum.lof ℂ ℕ H 2 δ')
            (fun i => DirectSum.of H (r' i) (c' i)) from rfl,
          divisorEquation Y m β hβ0 δ' (fun i => DirectSum.of H (r' i) (c' i)),
          numericalPairing_represented_singularKronecker Y.over N d δ' β hβ']
    exact hperm.trans hsum
  exact hAdiv n hn δ r c

end HodgeAtoms
