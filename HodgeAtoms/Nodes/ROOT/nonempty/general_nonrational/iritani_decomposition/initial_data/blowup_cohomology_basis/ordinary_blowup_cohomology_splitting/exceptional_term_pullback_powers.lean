module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1.api.cochain_cup_compatibility.rationalCohomologyTauCetiEquiv_cup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1.api.cochain_cup_compatibility.rationalCohomologyTauCetiEquiv
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api.rational_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.cochain_coefficient_naturality.pullback_cup_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.api.singularCohomologyCupPower_succ
import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic

public section

open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular

namespace HodgeAtoms

/-- One exceptional term on the divisor, before any pushforward: for a compatible rational
class `pQ` and complex class `pC` in degree `2` on `D`, a map `π : D ⟶ Z`, integers
`ℓ, k, t` with `2ℓ + 2 ≤ t` and `k = t - 2ℓ - 2`, and a rational class `β` of degree `k`
on `Z`, applying `cochainModelComparison ℚ` and then `rationalToComplexCohomology` on `D`
in degree `t - 2` to the `classOnD` of `underlying_q_bijection.v1` gives the complex cup
product of the `ℓ`-th cup power of `pC` with the pullback along `π` of the compared `β`,
transported from degree `2ℓ + k` to degree `t - 2`. -/
@[blueprint "exceptional_term_pullback_powers"]
theorem exceptionalTermPullbackPowers
    {D Z : Type} [TopologicalSpace D] [TopologicalSpace Z] {π : TopCat.of D ⟶ TopCat.of Z}
    (pQ : Cohomology ℚ (TopCat.of D) 2)
    (pC : (TopCat.of D).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2)
    (hclass : rationalToComplexCohomology (TopCat.of D) 2
      ((cochainModelComparison ℚ (TopCat.of D) 2).hom pQ) = pC)
    (ℓ k t : ℕ) (hk : k = t - 2 * ℓ - 2) (hkt : 2 * ℓ + 2 ≤ t)
    (β : Cohomology ℚ (TopCat.of Z) k) :
    let pPow : ∀ s : ℕ, Cohomology ℚ (TopCat.of D) (2 * (s + 1)) :=
      fun s => Nat.rec
        (motive := fun s => Cohomology ℚ (TopCat.of D) (2 * (s + 1)))
        pQ
        (fun s prev => rationalCohomologyCupOnHC (TopCat.of D) (2 * (s + 1)) 2 prev pQ)
        s
    let classOnD : Cohomology ℚ (TopCat.of D) (t - 2) :=
      if hℓ : ℓ = 0 then
        Eq.mp (by
          have hd : k = t - 2 := by omega
          rw [hd]) (cohomologyMap ℚ k π β)
      else
        Eq.mp (by
          have hcup : 2 * ℓ + k = t - 2 := by omega
          exact congrArg (fun j => (Cohomology ℚ (TopCat.of D) j : Type)) hcup)
          (rationalCohomologyCupOnHC (TopCat.of D) (2 * ℓ) k
            (Eq.mp (by
              have hl0 : 1 ≤ ℓ := by omega
              have hcast : 2 * ((ℓ - 1) + 1) = 2 * ℓ := by omega
              exact congrArg (fun j => (Cohomology ℚ (TopCat.of D) j : Type)) hcast)
              (pPow (ℓ - 1)))
            (cohomologyMap ℚ k π β))
    rationalToComplexCohomology (TopCat.of D) (t - 2)
        ((cochainModelComparison ℚ (TopCat.of D) (t - 2)).hom classOnD)
      = Eq.mp (congrArg
          (fun n => ((TopCat.of D).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type))
          (show 2 * ℓ + k = t - 2 by omega))
          ((TopCat.of D).singularCup ℂ
            (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℂ ℂ)).inv
            (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℂ ℂ)).hom
            (2 * ℓ) k (2 * ℓ + k) rfl
            ((singularCohomologyCupPower (TopCat.of D) pC).val ℓ)
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ) π k).hom
              (rationalToComplexCohomology (TopCat.of Z) k
                ((cochainModelComparison ℚ (TopCat.of Z) k).hom β)))) := by
  intro pPow classOnD
  have hj_cup : ∀ (p q : ℕ)
      (α : (TopCat.of D).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) p)
      (β' : (TopCat.of D).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) q),
      rationalToComplexCohomology (TopCat.of D) (p + q)
          ((TopCat.of D).singularCup ℚ
            (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).inv
            (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).hom
            p q (p + q) rfl α β')
        = (TopCat.of D).singularCup ℂ
            (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℂ ℂ)).inv
            (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℂ ℂ)).hom
            p q (p + q) rfl
            (rationalToComplexCohomology (TopCat.of D) p α)
            (rationalToComplexCohomology (TopCat.of D) q β') := by
    intro p q α β'
    have h := (rationalToComplex_pullback_cup_unit
      (X := TopCat.of D) (Y := TopCat.of D) (𝟙 _)).2.1 p q α β'
    simp only [rationalToComplexCohomology_apply]
    exact h
  have hj_pull : ∀ (n : ℕ)
      (b : (TopCat.of Z).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n),
      rationalToComplexCohomology (TopCat.of D) n
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
            (M := ModuleCat.of ℚ ℚ) π n).hom b)
        = (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) π n).hom
            (rationalToComplexCohomology (TopCat.of Z) n b) := by
    intro n b
    have h := ConcreteCategory.congr_hom ((rationalToComplex_pullback_cup_unit π).1 n) b
    simp only [ModuleCat.comp_apply, ModuleCat.restrictScalars.map_apply] at h
    simp only [rationalToComplexCohomology_apply]
    exact h
  have hcast_J : ∀ {a b : ℕ} (e : a = b) (x : Cohomology ℚ (TopCat.of D) a),
      rationalToComplexCohomology (TopCat.of D) b
          ((cochainModelComparison ℚ (TopCat.of D) b).hom
            (Eq.mp (congrArg (fun n => (Cohomology ℚ (TopCat.of D) n : Type)) e) x))
        = Eq.mp (congrArg
            (fun n => ((TopCat.of D).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) e)
            (rationalToComplexCohomology (TopCat.of D) a
              ((cochainModelComparison ℚ (TopCat.of D) a).hom x)) := by
    intro a b e x
    subst e
    rfl
  have hcupTau : ∀ (p q : ℕ) (a : Cohomology ℚ (TopCat.of D) p)
      (b : Cohomology ℚ (TopCat.of D) q),
      (cochainModelComparison ℚ (TopCat.of D) (p + q)).hom
          (rationalCohomologyCupOnHC (TopCat.of D) p q a b)
        = (TopCat.of D).singularCup ℚ
            (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).inv
            (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).hom
            p q (p + q) rfl
            ((cochainModelComparison ℚ (TopCat.of D) p).hom a)
            ((cochainModelComparison ℚ (TopCat.of D) q).hom b) :=
    fun p q a b => rationalCohomologyTauCetiEquiv_cup (TopCat.of D) p q a b
  have hunit_cup : ∀ (q : ℕ)
      (b : (TopCat.of D).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q),
      (TopCat.of D).singularCup ℂ
          (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℂ ℂ)).inv
          (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℂ ℂ)).hom
          0 q q (Nat.zero_add q)
          (((TopCat.of D).singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ
            (ModuleCat.of ℂ ℂ)).homologyπ 0
            ((TopCat.of D).constSingularCocycle ℂ (𝟙 _)))
          b = b :=
    fun q b => TopCat.singularCup_constSingularCocycle_left (TopCat.of D) ℂ
      (by aesop_cat)
      (by erw [MonoidalCategory.id_whiskerRight, CategoryTheory.Category.id_comp])
      (Nat.zero_add q) b
  have hunit_cup_gen : ∀ (p q r : ℕ) (h : p + q = r) (e : r = q) (hp : p = 0)
      (b : (TopCat.of D).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q),
      Eq.mp (congrArg
          (fun n => ((TopCat.of D).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) e)
          ((TopCat.of D).singularCup ℂ
            (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℂ ℂ)).inv
            (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℂ ℂ)).hom
            p q r h
            (Eq.mp (congrArg
              (fun n => ((TopCat.of D).singularCohomology
                (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) hp.symm)
              (((TopCat.of D).singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ
                (ModuleCat.of ℂ ℂ)).homologyπ 0
                ((TopCat.of D).constSingularCocycle ℂ (𝟙 _))))
            b) = b := by
    intro p q r h e hp b
    subst hp
    subst e
    exact hunit_cup r b
  have hpow0 : (singularCohomologyCupPower (TopCat.of D) pC).val 0 =
      (((TopCat.of D).singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ)).homologyπ 0
        ((TopCat.of D).constSingularCocycle ℂ (𝟙 _))) :=
    (singularCohomologyCupPower (TopCat.of D) pC).2.1
  have hpow : ∀ s : ℕ,
      rationalToComplexCohomology (TopCat.of D) (2 * (s + 1))
          ((cochainModelComparison ℚ (TopCat.of D) (2 * (s + 1))).hom (pPow s))
        = (singularCohomologyCupPower (TopCat.of D) pC).val (s + 1) := by
    intro s
    induction s with
    | zero =>
      have h1 : (singularCohomologyCupPower (TopCat.of D) pC).val 1 = pC := by
        rw [singularCohomologyCupPower_succ (TopCat.of D) pC 0, hpow0]
        exact hunit_cup 2 pC
      change rationalToComplexCohomology (TopCat.of D) 2
          ((cochainModelComparison ℚ (TopCat.of D) 2).hom pQ) = _
      rw [hclass, h1]
    | succ s ih =>
      have hstep : pPow (s + 1) =
          rationalCohomologyCupOnHC (TopCat.of D) (2 * (s + 1)) 2 (pPow s) pQ := rfl
      rw [hstep]
      erw [hcupTau, hj_cup, ih, hclass]
      exact (singularCohomologyCupPower_succ (TopCat.of D) pC (s + 1)).symm
  by_cases hℓ : ℓ = 0
  · subst hℓ
    have hk0 : k = t - 2 := by omega
    subst hk0
    have hclassOnD : classOnD = cohomologyMap ℚ (t - 2) π β := by
      change (if h : (0 : ℕ) = 0 then Eq.mp _ (cohomologyMap ℚ (t - 2) π β) else _) = _
      rw [dif_pos rfl]
      rfl
    rw [hclassOnD, rationalCochainModelComparison_naturality, hj_pull, hpow0]
    exact (hunit_cup_gen (2 * 0) (t - 2) (2 * 0 + (t - 2)) rfl (by omega) rfl _).symm
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hℓ
    have hclassOnD : classOnD = Eq.mp (congrArg
        (fun j => (Cohomology ℚ (TopCat.of D) j : Type))
        (show 2 * (s + 1) + k = t - 2 by omega))
        (rationalCohomologyCupOnHC (TopCat.of D) (2 * (s + 1)) k (pPow s)
          (cohomologyMap ℚ k π β)) := by
      change (if h : s + 1 = 0 then _ else Eq.mp _
        (rationalCohomologyCupOnHC (TopCat.of D) (2 * (s + 1)) k
          (Eq.mp _ (pPow ((s + 1) - 1))) (cohomologyMap ℚ k π β))) = _
      rw [dif_neg (by omega)]
      rfl
    rw [hclassOnD, hcast_J, hcupTau, rationalCochainModelComparison_naturality,
      hj_cup, hj_pull, hpow s]
    congr 1
    omega

end HodgeAtoms
