module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1
public import SymplecticGeometry.AlgebraicTopology.Cohomology.LerayHirsch.Bundle
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api.rational_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1.api.cochain_cup_compatibility.rationalCohomologyTauCetiEquiv_cup
import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public section

open CategoryTheory MonoidalCategory AlgebraicTopology AlgebraicTopology.Singular
open scoped BigOperators DirectSum

namespace HodgeAtoms

/-- The concrete coefficient map contains the image of the corresponding Leray–Hirsch map. -/
@[blueprint "local_trivialization_power_basis_surjective_lh_range"]
theorem local_trivialization_power_basis_surjective_lh_range
    {TZ TD : TopCat.{0}} (πTop : TD ⟶ TZ) (r deg : ℕ)
    (pPow : ∀ t : ℕ, Cohomology ℚ TD (2 * (t + 1))) :
    let ι : ℕ → Type := fun d =>
      {a : Option (Fin (r - 1)) // d = match a with
        | none => 0
        | some l => 2 * (l.val + 1)}
    let e : ∀ d, ι d → ↑(TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) d) :=
      fun d i => by
        rcases i with ⟨a, ha⟩
        cases a with
        | none =>
            have hd : d = 0 := by simpa using ha
            exact hd.symm ▸ TD.singularCohomologyZeroOne
        | some l =>
            have hd : d = 2 * (l.val + 1) := by simpa using ha
            exact hd.symm ▸ ((cochainModelComparison ℚ TD (2 * (l.val + 1))).hom (pPow l.val))
    let qterm (l : Fin (r - 1))
        (βs : Π l : Fin (r - 1),
          if _h : 2 * l.val + 2 ≤ deg then
            (Cohomology ℚ TZ (deg - 2 * l.val - 2) : Type)
          else PUnit) : Cohomology ℚ TD deg :=
      if h : 2 * l.val + 2 ≤ deg then
        let d := deg - 2 * l.val - 2
        let β : Cohomology ℚ TZ d := Eq.mp (dite_eq_left h) (βs l)
        let βD : Cohomology ℚ TD d := cohomologyMap ℚ d πTop β
        Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type))
          (by dsimp [d]; omega : 2 * (l.val + 1) + d = deg))
          (rationalCohomologyCupOnHC TD (2 * (l.val + 1)) d (pPow l.val) βD)
      else 0
    ∀ x : (⨁ j : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = deg}, ι pq.val.1,
        TZ.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) j.1.val.2),
      ∃ c : (Cohomology ℚ TZ deg : Type) ×
          (Π l : Fin (r - 1),
            if _h : 2 * l.val + 2 ≤ deg then
              (Cohomology ℚ TZ (deg - 2 * l.val - 2) : Type)
            else PUnit),
        (cochainModelComparison ℚ TD deg).hom
          (cohomologyMap ℚ deg πTop c.1 + ∑ l : Fin (r - 1), qterm l c.2) =
        TopCat.lerayHirsch πTop deg e x := by
  intro ι e qterm x
  -- The zero element of the dependent coefficient family, built branchwise.
  let zeroβs : Π l : Fin (r - 1), if _h : 2 * l.val + 2 ≤ deg then
      (Cohomology ℚ TZ (deg - 2 * l.val - 2) : Type) else PUnit :=
    fun l' => dite (2 * l'.val + 2 ≤ deg)
      (fun hh => Eq.mp (dite_eq_left hh).symm (0 : Cohomology ℚ TZ (deg - 2 * l'.val - 2)))
      (fun hh => Eq.mp (dite_eq_right hh).symm PUnit.unit)
  have gensym2 : ∀ {A B : Type} (e₁ e₂ : A = B) (x : B), Eq.mp e₁ (Eq.mp e₂.symm x) = x := by
    intro A B e₁ e₂ x
    subst e₁
    rfl
  have hcup_add : ∀ (T : TopCat.{0}) (p q : ℕ) (a : Cohomology ℚ T p)
      (b₁ b₂ : Cohomology ℚ T q),
      rationalCohomologyCupOnHC T p q a (b₁ + b₂) =
        rationalCohomologyCupOnHC T p q a b₁ + rationalCohomologyCupOnHC T p q a b₂ := by
    intro T p q a b₁ b₂
    apply (rationalCohomologyTauCetiEquiv T (p + q)).injective
    simp [rationalCohomologyTauCetiEquiv_cup, map_add]
  have hcup_zero : ∀ (T : TopCat.{0}) (p q : ℕ) (a : Cohomology ℚ T p),
      rationalCohomologyCupOnHC T p q a 0 = 0 := by
    intro T p q a
    apply (rationalCohomologyTauCetiEquiv T (p + q)).injective
    simp [rationalCohomologyTauCetiEquiv_cup]
  have hcupcomp : ∀ (p q : ℕ) (a : Cohomology ℚ TD p) (b : Cohomology ℚ TD q),
      (cochainModelComparison ℚ TD (p + q)).hom (rationalCohomologyCupOnHC TD p q a b) =
        TD.singularCup ℚ (λ_ _).inv (λ_ _).hom p q (p + q) rfl
          ((cochainModelComparison ℚ TD p).hom a) ((cochainModelComparison ℚ TD q).hom b) :=
    fun p q a b => rationalCohomologyTauCetiEquiv_cup TD p q a b
  have hcompinv : ∀ (T : TopCat.{0}) (n : ℕ)
      (x : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n),
      (cochainModelComparison ℚ T n).hom ((cochainModelComparison ℚ T n).inv x) = x := by
    intro T n x
    simp
  have hcastcomp : ∀ (T : TopCat.{0}) {m n : ℕ} (h : m = n) (y : Cohomology ℚ T m),
      (cochainModelComparison ℚ T n).hom
          (Eq.mp (congrArg (fun j => (Cohomology ℚ T j : Type)) h) y) =
        Eq.mp (congrArg (fun j => (T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) j : Type)) h) ((cochainModelComparison ℚ T m).hom y) := by
    intro T m n h y
    subst h
    rfl
  have hcastpullTau : ∀ {q q' : ℕ} (e : q = q')
      (x : TZ.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) q),
      TopCat.singularCohomologyMap πTop q'
          (Eq.mp (congrArg (fun j => (TZ.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
            (ModuleCat.of ℚ ℚ) j : Type)) e) x) =
        Eq.mp (congrArg (fun j => (TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) j : Type)) e) (TopCat.singularCohomologyMap πTop q x) := by
    intro q q' e x
    subst e
    rfl
  have hcastcupcollapse : ∀ {p q d : ℕ} (e : q = d) (hsum : p + d = deg) (hpq : p + q = deg)
      (x : TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) p)
      (y : TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) q),
      Eq.mp (congrArg (fun j => (TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) j : Type)) hsum)
          (TD.singularCup ℚ (λ_ _).inv (λ_ _).hom p d (p + d) rfl x
            (Eq.mp (congrArg (fun j => (TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) j : Type)) e) y)) =
        TD.singularCup ℚ (λ_ _).inv (λ_ _).hom p q deg hpq x y := by
    intro p q d e hsum hpq x y
    subst e
    subst hsum
    rfl
  have hcast_zero : ∀ {m n : ℕ} (h : m = n),
      Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type)) h) (0 : Cohomology ℚ TD m) =
        (0 : Cohomology ℚ TD n) := by
    intro m n h
    subst h
    rfl
  have hcast_add : ∀ {m n : ℕ} (h : m = n) (x y : Cohomology ℚ TD m),
      Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type)) h) (x + y) =
        Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type)) h) x +
          Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type)) h) y := by
    intro m n h x y
    subst h
    rfl
  have hcupcomm : ∀ (l : Fin (r - 1)) (q : ℕ)
      (h : 2 * (l.val + 1) + q = deg) (h' : q + 2 * (l.val + 1) = deg)
      (x : TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * (l.val + 1)))
      (y : TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) q),
      TD.singularCup ℚ (λ_ _).inv (λ_ _).hom q (2 * (l.val + 1)) deg h' y x =
        TD.singularCup ℚ (λ_ _).inv (λ_ _).hom (2 * (l.val + 1)) q deg h x y := by
    intro l q h h' x y
    have hμ : (β_ (𝟙_ (ModuleCat ℚ)) (𝟙_ (ModuleCat ℚ))).hom ≫
        (λ_ (𝟙_ (ModuleCat ℚ))).hom = (λ_ (𝟙_ (ModuleCat ℚ))).hom := by
      simp [MonoidalCategory.unitors_equal, MonoidalCategory.unitors_inv_equal]
    have hg := TopCat.singularCup_gradedComm_tensorUnit TD ℚ hμ h x y
    have hsign : ((-1 : ℤ)) ^ ((2 * (l.val + 1)) * q) = 1 := by
      rw [show (2 * (l.val + 1)) * q = 2 * ((l.val + 1) * q) by ring, pow_mul]
      simp
    calc TD.singularCup ℚ (λ_ _).inv (λ_ _).hom q (2 * (l.val + 1)) deg h' y x =
          ((-1 : ℤ)) ^ ((2 * (l.val + 1)) * q) •
            TD.singularCup ℚ (λ_ _).inv (λ_ _).hom (2 * (l.val + 1)) q deg h x y := hg
      _ = TD.singularCup ℚ (λ_ _).inv (λ_ _).hom (2 * (l.val + 1)) q deg h x y := by
          rw [hsign, one_zsmul]
  have hqterm_eval : ∀ (l : Fin (r - 1))
      (βs : Π l : Fin (r - 1), if _h : 2 * l.val + 2 ≤ deg then
        (Cohomology ℚ TZ (deg - 2 * l.val - 2) : Type) else PUnit),
      qterm l βs =
        if h : 2 * l.val + 2 ≤ deg then
          Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type))
              (show 2 * (l.val + 1) + (deg - 2 * l.val - 2) = deg by omega))
            (rationalCohomologyCupOnHC TD (2 * (l.val + 1)) (deg - 2 * l.val - 2)
              (pPow l.val)
              (cohomologyMap ℚ (deg - 2 * l.val - 2) πTop (Eq.mp (dite_eq_left h) (βs l))))
        else 0 :=
    fun l βs => rfl
  have hqterm_eq_of_apply_eq : ∀ (β₁ β₂ : Π l : Fin (r - 1), if _h : 2 * l.val + 2 ≤ deg then
        (Cohomology ℚ TZ (deg - 2 * l.val - 2) : Type) else PUnit) (l : Fin (r - 1)),
      β₁ l = β₂ l → qterm l β₁ = qterm l β₂ := by
    intro β₁ β₂ l h
    rw [hqterm_eval, hqterm_eval, h]
  have hqterm_zeroβs : ∀ l : Fin (r - 1), qterm l zeroβs = 0 := by
    intro l
    rw [hqterm_eval]
    by_cases h : 2 * l.val + 2 ≤ deg
    · rw [dite_eq_left h]
      have hβ : Eq.mp (dite_eq_left h) (zeroβs l) = 0 := by
        show Eq.mp (dite_eq_left h)
          (dite (2 * l.val + 2 ≤ deg)
            (fun hh => Eq.mp (dite_eq_left hh).symm (0 : Cohomology ℚ TZ (deg - 2 * l.val - 2)))
            (fun hh => Eq.mp (dite_eq_right hh).symm PUnit.unit)) = 0
        simp only [dite_eq_left h]
        apply gensym2
        exact dite_eq_left h
      rw [hβ, map_zero (cohomologyMap ℚ (deg - 2 * l.val - 2) πTop), hcup_zero]
      exact hcast_zero (by omega : 2 * (l.val + 1) + (deg - 2 * l.val - 2) = deg)
    · rw [dite_eq_right h]
  have hqterm_add : ∀ (β₁ β₂ : Π l : Fin (r - 1), if _h : 2 * l.val + 2 ≤ deg then
        (Cohomology ℚ TZ (deg - 2 * l.val - 2) : Type) else PUnit) (l : Fin (r - 1)),
      qterm l ((fun l' => dite (2 * l'.val + 2 ≤ deg)
          (fun hh => Eq.mp (dite_eq_left hh).symm
            (Eq.mp (dite_eq_left hh) (β₁ l') + Eq.mp (dite_eq_left hh) (β₂ l')))
          (fun hh => Eq.mp (dite_eq_right hh).symm PUnit.unit)) :
        Π l' : Fin (r - 1), if _h : 2 * l'.val + 2 ≤ deg then
          (Cohomology ℚ TZ (deg - 2 * l'.val - 2) : Type) else PUnit) =
        qterm l β₁ + qterm l β₂ := by
    intro β₁ β₂ l
    simp only [hqterm_eval]
    by_cases h : 2 * l.val + 2 ≤ deg
    · simp only [dite_eq_left h, gensym2, map_add, hcup_add]
      exact hcast_add (show 2 * (l.val + 1) + (deg - 2 * l.val - 2) = deg by omega) _ _
    · simp [dite_eq_right h]
  have hof : ∀ (j : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = deg}, ι pq.val.1)
      (a : TZ.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) j.1.val.2),
      DirectSum.of (fun j => TZ.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
          (ModuleCat.of ℚ ℚ) j.1.val.2) j a =
        DirectSum.lof ℚ _ (fun j => TZ.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
          (ModuleCat.of ℚ ℚ) j.1.val.2) j a :=
    fun j a => rfl
  induction x using DirectSum.induction_on with
  | zero =>
    refine ⟨(0, zeroβs), ?_⟩
    have hsum0 : (∑ l : Fin (r - 1), qterm l zeroβs) = 0 :=
      Finset.sum_eq_zero (fun l _ => hqterm_zeroβs l)
    rw [hsum0]
    simp [map_zero]
  | of j a =>
    obtain ⟨⟨⟨D, q⟩, hDq⟩, i⟩ := j
    obtain ⟨opt, ha⟩ := i
    cases opt with
    | none =>
      have hD : D = 0 := ha
      subst hD
      have hq : deg = q := by omega
      subst hq
      refine ⟨((cochainModelComparison ℚ TZ deg).inv a, zeroβs), ?_⟩
      have hsum0 : (∑ l : Fin (r - 1), qterm l zeroβs) = 0 :=
        Finset.sum_eq_zero (fun l _ => hqterm_zeroβs l)
      have hev : e 0 ⟨none, ha⟩ = TD.singularCohomologyZeroOne := rfl
      rw [hsum0, add_zero, hof]
      show _ = TopCat.lerayHirsch πTop deg e
        (DirectSum.lof ℚ _ (fun j : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = deg}, ι pq.val.1 =>
          (TZ.singularCohomology (𝟙_ (ModuleCat ℚ)) ℚ (𝟙_ (ModuleCat ℚ)) j.1.val.2 : Type))
          ⟨⟨(0, deg), hDq⟩, ⟨none, ha⟩⟩ a)
      rw [TopCat.lerayHirsch_lof, hev]
      simp only [rationalCochainModelComparison_naturality, hcompinv]
      exact (TopCat.singularCup_singularCohomologyZeroOne_right TD (by simp)
        (TopCat.singularCohomologyMap πTop deg a)).symm
    | some l =>
      have hD : D = 2 * (l.val + 1) := ha
      subst hD
      have hev : e (2 * (l.val + 1)) ⟨some l, ha⟩ =
          (cochainModelComparison ℚ TD (2 * (l.val + 1))).hom (pPow l.val) := rfl
      have hcond : 2 * l.val + 2 ≤ deg := by omega
      have hdq : deg - 2 * l.val - 2 = q := by omega
      refine ⟨(0, Function.update zeroβs l
        (Eq.mp (dite_eq_left hcond).symm
          (Eq.mp (congrArg (fun j => (Cohomology ℚ TZ j : Type)) hdq.symm)
            ((cochainModelComparison ℚ TZ q).inv a)))), ?_⟩
      have hsum_single : (∑ l' : Fin (r - 1), qterm l' (Function.update zeroβs l
            (Eq.mp (dite_eq_left hcond).symm
              (Eq.mp (congrArg (fun j => (Cohomology ℚ TZ j : Type)) hdq.symm)
                ((cochainModelComparison ℚ TZ q).inv a))))) =
          qterm l (Function.update zeroβs l
            (Eq.mp (dite_eq_left hcond).symm
              (Eq.mp (congrArg (fun j => (Cohomology ℚ TZ j : Type)) hdq.symm)
                ((cochainModelComparison ℚ TZ q).inv a)))) := by
        apply Finset.sum_eq_single l
        · intro l' _ hl'
          rw [hqterm_eq_of_apply_eq _ _ _ (Function.update_of_ne hl' _ _)]
          exact hqterm_zeroβs l'
        · intro hl
          exact absurd (Finset.mem_univ l) hl
      rw [hsum_single]
      simp only [map_zero, zero_add]
      rw [hqterm_eval, dite_eq_left hcond]
      have hextract : Eq.mp (dite_eq_left hcond)
            ((Function.update zeroβs l
              (Eq.mp (dite_eq_left hcond).symm
                (Eq.mp (congrArg (fun j => (Cohomology ℚ TZ j : Type)) hdq.symm)
                  ((cochainModelComparison ℚ TZ q).inv a)))) l) =
          Eq.mp (congrArg (fun j => (Cohomology ℚ TZ j : Type)) hdq.symm)
            ((cochainModelComparison ℚ TZ q).inv a) := by
        rw [Function.update_self]
        apply gensym2
        exact dite_eq_left hcond
      rw [hextract, hof]
      show _ = TopCat.lerayHirsch πTop deg e
        (DirectSum.lof ℚ _ (fun j : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = deg}, ι pq.val.1 =>
          (TZ.singularCohomology (𝟙_ (ModuleCat ℚ)) ℚ (𝟙_ (ModuleCat ℚ)) j.1.val.2 : Type))
          ⟨⟨(2 * (l.val + 1), q), hDq⟩, ⟨some l, ha⟩⟩ a)
      rw [TopCat.lerayHirsch_lof, hev, hcastcomp, hcupcomp,
        rationalCochainModelComparison_naturality, hcastcomp, hcompinv, hcastpullTau,
        hcastcupcollapse]
      exact (hcupcomm l q (by omega) (by omega) _ _).symm
      all_goals try show q = deg - 2 * l.val - 2
      all_goals omega
  | add x y hx hy =>
    obtain ⟨c1, hc1⟩ := hx
    obtain ⟨c2, hc2⟩ := hy
    refine ⟨(c1.1 + c2.1, ((fun l' => dite (2 * l'.val + 2 ≤ deg)
        (fun hh => Eq.mp (dite_eq_left hh).symm
          (Eq.mp (dite_eq_left hh) (c1.2 l') + Eq.mp (dite_eq_left hh) (c2.2 l')))
        (fun hh => Eq.mp (dite_eq_right hh).symm PUnit.unit)) :
      Π l' : Fin (r - 1), if _h : 2 * l'.val + 2 ≤ deg then
        (Cohomology ℚ TZ (deg - 2 * l'.val - 2) : Type) else PUnit)), ?_⟩
    have hsum : (∑ l : Fin (r - 1), qterm l ((fun l' => dite (2 * l'.val + 2 ≤ deg)
          (fun hh => Eq.mp (dite_eq_left hh).symm
            (Eq.mp (dite_eq_left hh) (c1.2 l') + Eq.mp (dite_eq_left hh) (c2.2 l')))
          (fun hh => Eq.mp (dite_eq_right hh).symm PUnit.unit)) :
        Π l' : Fin (r - 1), if _h : 2 * l'.val + 2 ≤ deg then
          (Cohomology ℚ TZ (deg - 2 * l'.val - 2) : Type) else PUnit)) =
        (∑ l : Fin (r - 1), qterm l c1.2) + (∑ l : Fin (r - 1), qterm l c2.2) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro l _
      exact hqterm_add c1.2 c2.2 l
    rw [hsum, map_add (cohomologyMap ℚ deg πTop), map_add (TopCat.lerayHirsch πTop deg e),
      ← hc1, ← hc2]
    simp only [map_add]
    abel

end HodgeAtoms
