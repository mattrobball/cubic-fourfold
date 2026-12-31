module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation.api
public import HodgeAtoms.Nodes.«def».iritani.descendant_coefficient_family.api
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.zero
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.linear
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.low_loop_powers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.descendant_ratio_unit_expansion.algebra

public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical BigOperators

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- The unit input of `OrdinaryFourierSolutionValue`, spelled with the `Classical` decision
instances the low-loop lemmas record: there the exponent type is an opaque variable, so `decide`
has to come from the deferred `Classical` instance. For the concrete product type `Λ × ℤ` the
`if` is instead elaborated with the product decidability instance, so the two spellings differ
definitionally; they are propositionally equal. -/
theorem unitIte_eq_lemma {Λ K : Type} [AddCommGroup Λ] [Fintype K] [LinearOrder K]
    (Y : SmoothProjectiveComplexVariety)
    (x : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :
    (fun (l : Λ × ℤ) (m : K →₀ ℕ) => if l = 0 ∧ m = 0 then Polynomial.C x else 0) =
    (fun (l : Λ × ℤ) (m : K →₀ ℕ) =>
      @ite (Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)) (l = 0 ∧ m = 0)
        (@instDecidableAnd _ _ (Classical.propDecidable (l = 0)) (m.instDecidableEq 0))
        (Polynomial.C x) 0) := by
  funext l m
  split_ifs <;> rfl

/-- A basis vector of a direct sum of an `ℕ`-indexed family of additive commutative groups lies
in only one homogeneous component: if it is written as an element of the `n`-th component and of
the `m`-th component then `n = m`. -/
theorem eq_of_directSum_of_basisVal {ι : Type*} {Ms : ℕ → Type*}
    [∀ n, AddCommGroup (Ms n)] [∀ n, Module ℂ (Ms n)]
    (b : Module.Basis ι ℂ (DirectSum ℕ Ms)) (a : ι) {n m : ℕ} {x : Ms n} {y : Ms m}
    (hx : b a = DirectSum.of Ms n x) (hy : b a = DirectSum.of Ms m y) : n = m := by
  by_contra hne
  have hxy : DirectSum.of Ms n x = DirectSum.of Ms m y := hx.symm.trans hy
  have hy0 : y = 0 := by
    have h := congrArg (fun v : DirectSum ℕ Ms => v m) hxy
    rw [DirectSum.of_eq_of_ne _ _ _ (fun h => hne h.symm), DirectSum.of_eq_same] at h
    exact h.symm
  have hz : b a = 0 := by
    rw [hy, hy0, map_zero]
  exact b.ne_zero a hz

/-- The power of `-1` only sees the parity of the exponent. -/
theorem neg_one_pow_eq_of_modEq_two {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : ℂ) ^ a = (-1 : ℂ) ^ b := by
  have key : ∀ n : ℕ, (-1 : ℂ) ^ n = (-1 : ℂ) ^ (n % 2) := fun n => by
    conv_lhs => rw [show n = n % 2 + 2 * (n / 2) from (Nat.mod_add_div n 2).symm]
    rw [pow_add, pow_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow, mul_one]
  rw [key a, key b, h]

/-- The defining family of `IsDescendantPowerSeriesEvaluation` gives the four low-loop
coefficients of the unit column of the matrix: at loop degree zero the coefficients are those
of the input (the unit at the trivial exponent), and at loop degree minus one they are the
parameter series. -/
theorem descendant_unit_column_hypotheses
    {Λ K : Type} [AddCommGroup Λ]
    [Fintype K] [LinearOrder K]
    (Y : SmoothProjectiveComplexVariety)
    (b : Module.Basis K ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (degree : K → ℤ) (p : K → ZMod 2)
    (hdeg_par : ∀ a : K, Odd (degree a) ↔ p a = 1)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (hex00 : exponent 0 = 0)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (hchar : character 0 = 1)
    (D : AddSubmonoid Λ) (energy : D →+ ℝ)
    (u : K → TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)))
      D energy)
    (hu0 : ∀ i, ((u i).coeff 0).coeff 0 = 0)
    (δ : K → ℕ)
    (hb : ∀ a, ∃ x, b a = DirectSum.of _ (δ a) x)
    (hδ : ∀ a, (δ a : ZMod 2) = p a)
    (desc : Matrix K K (𝒮(p, energy, PowerSeries (LaurentSeries ℂ))))
    (hdesc : IsDescendantPowerSeriesEvaluation Y b degree p D energy exponent character u
      desc) :
    let A := PowerSeries (LaurentSeries ℂ)
    let R := 𝒮(p, energy, A)
    let coefPow (a : R) (d : D) (m : K →₀ ℕ) (k : ℤ) (n : ℕ) : ℂ :=
      (PowerSeries.coeff n ((a.coeff d).coeff m)).coeff k
    let unitVec : K → R := fun j =>
      TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p (AlgHom.id A A)
          (PowerSeries.C (HahnSeries.single (0 : ℤ) (b.repr 1 j))))
    let origin (a : R) : R :=
      TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p (AlgHom.id A A) ((a.coeff 0).coeff 0))
    let B : Matrix K K R := desc.map origin
    (∀ i j, PowerSeries.coeff 0 (((desc i j).coeff 0).coeff 0) =
      if i = j then 1 else 0) ∧
    (∀ i k, coefPow ((B.mulVec unitVec) i) 0 0 k 1 = 0) ∧
    (∀ i d m k, coefPow ((desc.mulVec unitVec) i) d m k 0 =
      if d = 0 ∧ m = 0 ∧ k = 0 then b.repr 1 i else 0) ∧
    (∀ i d m k, coefPow ((desc.mulVec unitVec) i) d m k 1 =
      ((-1 : ℂ) ^ (TauCeti.oddDegree p m * (p i).val)) *
        (((u i).coeff d).coeff m).coeff k) := by
  classical
  intro A R coefPow unitVec origin B
  have hdesc1 := (isDescendantPowerSeriesEvaluation_iff Y b degree p D energy exponent
    character u desc).mp hdesc
  have hdesc2 := (isDescendantCoefficientFamily_iff Y b degree p D energy exponent
    character u (fun i j d m k z => if z ≤ 0 then
      (PowerSeries.coeff (-z).toNat (((desc i j).coeff d).coeff m)).coeff k else 0)).mp hdesc1
  obtain ⟨δ₀, hδ₀, hfam⟩ := hdesc2
  have hδ₀eq : δ₀ = δ := funext fun a => by
    obtain ⟨x₀, hx₀⟩ := hδ₀ a
    obtain ⟨x, hx⟩ := hb a
    exact eq_of_directSum_of_basisVal b a hx₀ hx
  subst δ₀
  let bulk' : (Λ × ℤ) → (K →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ :=
    fun l m => if h : l.1 ∈ D then
      ∑ a, ((((u a).coeff ⟨l.1, h⟩).coeff m).coeff l.2) • b a else 0
  let outS : K → (Λ × ℤ) → (K →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over)
      ℂ := fun j l m z =>
    if h : l.1 ∈ D then ∑ i, ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
      (if z ≤ 0 then
        (PowerSeries.coeff (-z).toNat (((desc i j).coeff ⟨l.1, h⟩).coeff m)).coeff l.2
      else 0)) • b i else 0
  let outSum : (Λ × ℤ) → (K →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over)
      ℂ := fun l m z =>
    if h : l.1 ∈ D then ∑ i, ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
      (if z ≤ 0 then
        (PowerSeries.coeff (-z).toNat ((((desc.mulVec unitVec) i).coeff ⟨l.1, h⟩).coeff m)).coeff l.2
      else 0)) • b i else 0
  have hfam' : ∀ j, OrdinaryFourierSolutionValue Y degree exponent character bulk'
      (fun (l : Λ × ℤ) (m : K →₀ ℕ) =>
        if l = 0 ∧ m = 0 then Polynomial.C (b j) else 0) (outS j) :=
    hfam
  have hstep : ∀ s : Finset K,
      OrdinaryFourierSolutionValue Y degree exponent character bulk'
        (∑ j ∈ s, (b.repr 1 j) •
          (fun (l : Λ × ℤ) (m : K →₀ ℕ) =>
            if l = 0 ∧ m = 0 then Polynomial.C (b j) else 0))
        (∑ j ∈ s, (b.repr 1 j) • outS j) := by
    intro s
    induction s using Finset.induction with
    | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        exact ordinaryFourierSolutionValue_zero Y degree exponent character bulk'
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact ordinaryFourierSolutionValue_add Y degree exponent character bulk'
          (ordinaryFourierSolutionValue_smul Y degree exponent character bulk' (b.repr 1 a)
            (hfam' a)) ih
  have hv : (∑ j, (b.repr 1 j) •
      (fun (l : Λ × ℤ) (m : K →₀ ℕ) => if l = 0 ∧ m = 0 then Polynomial.C (b j) else 0)) =
      (fun (l : Λ × ℤ) (m : K →₀ ℕ) =>
        if l = 0 ∧ m = 0 then Polynomial.C 1 else 0) := by
    funext l m
    by_cases hlm : l = 0 ∧ m = 0
    · obtain ⟨rfl, rfl⟩ := hlm
      show (∑ j, (b.repr 1 j) •
          (fun (l : Λ × ℤ) (m : K →₀ ℕ) =>
            if l = 0 ∧ m = 0 then Polynomial.C (b j) else 0)) (0 : Λ × ℤ) (0 : K →₀ ℕ) =
        (if (0 : Λ × ℤ) = 0 ∧ (0 : K →₀ ℕ) = 0 then Polynomial.C 1 else 0)
      split_ifs with h0
      · have hpos : (∑ j, (b.repr 1 j) •
            (fun (l : Λ × ℤ) (m : K →₀ ℕ) =>
              if l = 0 ∧ m = 0 then Polynomial.C (b j) else 0)) (0 : Λ × ℤ) (0 : K →₀ ℕ) =
            ∑ j, Polynomial.C ((b.repr 1 j) • b j) := by
          rw [Finset.sum_apply, Finset.sum_apply]
          refine Finset.sum_congr rfl fun j _ => ?_
          show (b.repr 1 j) • (if (0 : Λ × ℤ) = 0 ∧ (0 : K →₀ ℕ) = 0 then
              Polynomial.C (b j) else 0) = Polynomial.C ((b.repr 1 j) • b j)
          split_ifs
          exact Polynomial.smul_C (b.repr 1 j) (b j)
        rw [hpos, ← map_sum Polynomial.C]
        congr 1
        exact b.sum_repr 1
      · exact absurd ⟨rfl, rfl⟩ h0
    · simp [hlm]
  have ho : (∑ j, (b.repr 1 j) • outS j) = outSum := by
    funext l m z
    rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
    show (∑ j, (b.repr 1 j) • (if h : l.1 ∈ D then ∑ i, ((-1 : ℂ) ^
          (TauCeti.oddDegree p m * δ i) *
            (if z ≤ 0 then
              (PowerSeries.coeff (-z).toNat (((desc i j).coeff ⟨l.1, h⟩).coeff m)).coeff l.2
            else 0)) • b i else 0)) =
      (if h : l.1 ∈ D then ∑ i, ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
            (if z ≤ 0 then
              (PowerSeries.coeff (-z).toNat
                ((((desc.mulVec unitVec) i).coeff ⟨l.1, h⟩).coeff m)).coeff l.2
            else 0)) • b i else 0)
    split_ifs with hD hz
    · have hcv : ∀ i, (PowerSeries.coeff (-z).toNat
            ((((desc.mulVec unitVec) i).coeff ⟨l.1, hD⟩).coeff m)).coeff l.2 =
            ∑ j, (PowerSeries.coeff (-z).toNat
              (((desc i j).coeff ⟨l.1, hD⟩).coeff m)).coeff l.2 * b.repr 1 j := by
          intro i
          have h := constVector_mulVec_coeff p energy (fun j => b.repr 1 j) desc i ⟨l.1, hD⟩ m
            l.2 (-z).toNat
          dsimp only at h
          exact h
      rw [Finset.sum_congr rfl fun j _ => Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hscalar : (∑ j, b.repr 1 j * ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
            (PowerSeries.coeff (-z).toNat (((desc i j).coeff ⟨l.1, hD⟩).coeff m)).coeff l.2)) =
          (-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
            (PowerSeries.coeff (-z).toNat ((((desc.mulVec unitVec) i).coeff ⟨l.1, hD⟩).coeff m)).coeff l.2 := by
        have h1 : (∑ j, b.repr 1 j * ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
              (PowerSeries.coeff (-z).toNat (((desc i j).coeff ⟨l.1, hD⟩).coeff m)).coeff l.2)) =
            ∑ j, (-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
              (((PowerSeries.coeff (-z).toNat (((desc i j).coeff ⟨l.1, hD⟩).coeff m)).coeff l.2) *
                b.repr 1 j) :=
          Finset.sum_congr rfl fun j _ => by ring
        rw [h1, ← Finset.mul_sum, ← hcv i]
      rw [Finset.sum_congr rfl fun j _ =>
          smul_smul (b.repr 1 j)
            ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
              (PowerSeries.coeff (-z).toNat (((desc i j).coeff ⟨l.1, hD⟩).coeff m)).coeff l.2)
            (b i),
        ← Finset.sum_smul, hscalar]
    · simp only [mul_zero, zero_smul, smul_zero, Finset.sum_const_zero]
    · simp only [smul_zero, Finset.sum_const_zero]
  have hcombo : OrdinaryFourierSolutionValue Y degree exponent character bulk'
      (fun (l : Λ × ℤ) (m : K →₀ ℕ) => if l = 0 ∧ m = 0 then Polynomial.C 1 else 0) outSum := by
    have h := hstep Finset.univ
    rw [hv, ho] at h
    exact h
  have hB0 : ∀ i j : K, PowerSeries.coeff 0 (((desc i j).coeff 0).coeff 0) =
      if i = j then 1 else 0 := by
    intro i j
    have hcol : ∀ k : ℤ, (PowerSeries.coeff 0 (((desc i j).coeff 0).coeff 0)).coeff k =
        if i = j ∧ k = 0 then 1 else 0 := by
      intro k
      have h0 : (0 : Λ) ∈ D := D.zero_mem
      have hcoe : ∀ h : (0 : Λ) ∈ D, (⟨(0 : Λ), h⟩ : D) = 0 := fun _ => Subtype.ext rfl
      have hs0 : TauCeti.oddDegree p (0 : K →₀ ℕ) = 0 := map_zero (TauCeti.oddDegree p)
      have hg : outS j ((0 : Λ), k) (0 : K →₀ ℕ) 0 =
          @ite _ ((((0 : Λ), k) : Λ × ℤ) = 0 ∧ (0 : K →₀ ℕ) = 0)
            (@instDecidableAnd _ _ (Classical.propDecidable _) (Finsupp.instDecidableEq 0 0))
            (b j) 0 :=
        ordinaryFourierSolutionValue_loop_zero Y degree exponent hex00 character hchar bulk' (b j) (outS j) (unitIte_eq_lemma (Λ := Λ) (K := K) Y (b j) ▸ hfam' j) ((0 : Λ), k) (0 : K →₀ ℕ)
      have hz0 : outS j ((0 : Λ), k) (0 : K →₀ ℕ) 0 =
          ∑ i', (PowerSeries.coeff 0 (((desc i' j).coeff 0).coeff 0)).coeff k • b i' := by
        show (if h : (0 : Λ) ∈ D then ∑ i', ((-1 : ℂ) ^
              (TauCeti.oddDegree p (0 : K →₀ ℕ) * δ i') *
                (if (0 : ℤ) ≤ 0 then
                  (PowerSeries.coeff (-(0 : ℤ)).toNat (((desc i' j).coeff ⟨(0 : Λ), h⟩).coeff 0)).coeff k
                else 0)) • b i' else 0) = _
        rw [dite_eq_left h0]
        refine Finset.sum_congr rfl fun i' _ => ?_
        rw [ite_eq_left (le_refl 0 : (0 : ℤ) ≤ 0), show (-(0 : ℤ)).toNat = 0 from rfl, hcoe h0, hs0,
          zero_mul, pow_zero, one_mul]
      have h1 : b.repr (∑ i', (PowerSeries.coeff 0 (((desc i' j).coeff 0).coeff 0)).coeff k •
            b i') i =
          (PowerSeries.coeff 0 (((desc i j).coeff 0).coeff 0)).coeff k := by
        rw [map_sum, Finset.sum_apply', Finset.sum_eq_single i]
        · rw [map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul,
            mul_one]
        · intro j' _ hj'
          rw [map_smul, b.repr_self, Finsupp.smul_apply,
            Finsupp.single_eq_of_ne' hj', smul_eq_mul, mul_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hz0] at hg
      by_cases hkz : ((0 : Λ), k) = 0 ∧ (0 : K →₀ ℕ) = 0
      · rw [ite_eq_left hkz] at hg
        have hk : k = 0 := congrArg Prod.snd hkz.1
        subst hk
        have h := congrArg (fun v => b.repr v i) hg
        rw [h1, b.repr_self] at h
        by_cases hij : i = j
        · subst hij
          rw [Finsupp.single_eq_same] at h
          rw [ite_eq_left ⟨rfl, rfl⟩]
          exact h
        · rw [Finsupp.single_eq_of_ne' (fun h' => hij h'.symm)] at h
          rw [ite_eq_right (fun h' => hij h'.1)]
          exact h
      · rw [ite_eq_right hkz] at hg
        have hk : k ≠ 0 := by intro hk0; subst hk0; exact hkz ⟨rfl, rfl⟩
        have h := congrArg (fun v => b.repr v i) hg
        rw [h1, map_zero, Finsupp.zero_apply] at h
        rw [ite_eq_right (fun h' => hk h'.2)]
        exact h
    refine HahnSeries.ext (funext fun k => ?_)
    rw [hcol k]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      by_cases hk : k = 0
      · subst hk
        rw [ite_eq_left ⟨rfl, rfl⟩, HahnSeries.coeff_one, ite_eq_left rfl]
      · rw [ite_eq_right (fun h => hk h.2), HahnSeries.coeff_one, ite_eq_right hk]
    · rw [ite_eq_right hij, HahnSeries.coeff_zero, ite_eq_right (fun h => hij h.1)]
  have hss : ∀ m : K →₀ ℕ, ∀ i : K,
      (-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) * (-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) = 1 := by
    intro m i
    rw [← pow_add, show TauCeti.oddDegree p m * δ i + TauCeti.oddDegree p m * δ i =
      2 * (TauCeti.oddDegree p m * δ i) by ring, pow_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num,
      one_pow]
  have hW0 : ∀ (i : K) (d : D) (m : K →₀ ℕ) (k : ℤ),
      coefPow ((desc.mulVec unitVec) i) d m k 0 =
        if d = 0 ∧ m = 0 ∧ k = 0 then (b.repr 1) i else 0 := by
    intro i d m k
    show (PowerSeries.coeff 0 ((((desc.mulVec unitVec) i).coeff d).coeff m)).coeff k =
      if d = 0 ∧ m = 0 ∧ k = 0 then (b.repr 1) i else 0
    have hdl : (d : Λ) ∈ D := d.property
    have hcoe : (⟨(d : Λ), hdl⟩ : D) = d := Subtype.ext rfl
    have hg : outSum ((d : Λ), k) m 0 =
        @ite _ ((((d : Λ), k) : Λ × ℤ) = 0 ∧ m = 0)
          (@instDecidableAnd _ _ (Classical.propDecidable _) (m.instDecidableEq 0))
          1 0 :=
      ordinaryFourierSolutionValue_loop_zero Y degree exponent hex00 character hchar bulk' 1 outSum (unitIte_eq_lemma (Λ := Λ) (K := K) Y 1 ▸ hcombo) ((d : Λ), k) m
    have hz0 : outSum ((d : Λ), k) m 0 =
        ∑ i', ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i') *
          (PowerSeries.coeff 0 ((((desc.mulVec unitVec) i').coeff d).coeff m)).coeff k) • b i' := by
      show (if h : (d : Λ) ∈ D then ∑ i', ((-1 : ℂ) ^
            (TauCeti.oddDegree p m * δ i') *
              (if (0 : ℤ) ≤ 0 then
                (PowerSeries.coeff (-(0 : ℤ)).toNat
                  ((((desc.mulVec unitVec) i').coeff ⟨(d : Λ), h⟩).coeff m)).coeff k
              else 0)) • b i' else 0) = _
      rw [dite_eq_left hdl]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [ite_eq_left (le_refl 0 : (0 : ℤ) ≤ 0), show (-(0 : ℤ)).toNat = 0 from rfl, hcoe]
    rw [hz0] at hg
    have hcond : ((((d : Λ), k) : Λ × ℤ) = 0 ∧ m = 0) ↔ (d = 0 ∧ m = 0 ∧ k = 0) := by
      rw [Prod.ext_iff]
      constructor
      · rintro ⟨⟨hd', hk⟩, hm⟩
        exact ⟨Subtype.ext hd', hm, hk⟩
      · rintro ⟨rfl, rfl, rfl⟩
        exact ⟨⟨rfl, rfl⟩, rfl⟩
    simp only [hcond] at hg
    have h1 : b.repr (∑ i', ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i') *
          (PowerSeries.coeff 0 ((((desc.mulVec unitVec) i').coeff d).coeff m)).coeff k) • b i') i =
        (-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
          (PowerSeries.coeff 0 ((((desc.mulVec unitVec) i).coeff d).coeff m)).coeff k := by
      rw [map_sum, Finset.sum_apply', Finset.sum_eq_single i]
      · rw [map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul,
          mul_one]
      · intro j _ hj
        rw [map_smul, b.repr_self, Finsupp.smul_apply,
          Finsupp.single_eq_of_ne' hj, smul_eq_mul, mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    have h2 : b.repr (if d = 0 ∧ m = 0 ∧ k = 0 then (1 : OrdinaryCohomologyRing
          (ComplexPoint Y.over) ℂ) else 0) i =
        if d = 0 ∧ m = 0 ∧ k = 0 then (b.repr 1) i else 0 := by
      by_cases hc : d = 0 ∧ m = 0 ∧ k = 0
      · rw [ite_eq_left hc, ite_eq_left hc]
      · rw [ite_eq_right hc, ite_eq_right hc, map_zero, Finsupp.zero_apply]
    have h3 := congrArg (fun v => b.repr v i) hg
    rw [h1, h2] at h3
    have ha : (PowerSeries.coeff 0 ((((desc.mulVec unitVec) i).coeff d).coeff m)).coeff k =
        (-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
          (if d = 0 ∧ m = 0 ∧ k = 0 then (b.repr 1) i else 0) := by
      calc (PowerSeries.coeff 0 ((((desc.mulVec unitVec) i).coeff d).coeff m)).coeff k
          = (-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
              ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
                (PowerSeries.coeff 0 ((((desc.mulVec unitVec) i).coeff d).coeff m)).coeff k) := by
            rw [← mul_assoc, hss m i, one_mul]
        _ = (-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
              (if d = 0 ∧ m = 0 ∧ k = 0 then (b.repr 1) i else 0) := by rw [h3]
    by_cases hc : d = 0 ∧ m = 0 ∧ k = 0
    · obtain ⟨rfl, rfl, rfl⟩ := hc
      rw [map_zero (TauCeti.oddDegree p), zero_mul, pow_zero, one_mul] at ha
      rw [ha, ite_eq_left ⟨rfl, rfl, rfl⟩]
    · rw [ha, ite_eq_right hc, mul_zero]
  have hW1 : ∀ (i : K) (d : D) (m : K →₀ ℕ) (k : ℤ),
      coefPow ((desc.mulVec unitVec) i) d m k 1 =
        ((-1 : ℂ) ^ (TauCeti.oddDegree p m * (p i).val)) *
          (((u i).coeff d).coeff m).coeff k := by
    intro i d m k
    show (PowerSeries.coeff 1 ((((desc.mulVec unitVec) i).coeff d).coeff m)).coeff k =
      ((-1 : ℂ) ^ (TauCeti.oddDegree p m * (p i).val)) * (((u i).coeff d).coeff m).coeff k
    have hτrep : ∀ (l : Λ × ℤ) (m' : K →₀ ℕ),
        (∃ a : K, Odd (degree a) ∧ 1 < m' a) → bulk' l m' = 0 := by
      intro l m' hrep
      obtain ⟨a, haOdd, ham⟩ := hrep
      have hpa : p a = 1 := (hdeg_par a).mp haOdd
      have hm : ¬ TauCeti.OddSquarefree p m' := by
        rw [TauCeti.oddSquarefree_iff]
        intro hcontra
        have hcon := hcontra a hpa
        omega
      show (if h : l.1 ∈ D then ∑ a', ((((u a').coeff ⟨l.1, h⟩).coeff m').coeff l.2) • b a'
        else 0) = 0
      by_cases h : l.1 ∈ D
      · rw [dite_eq_left h]
        refine Finset.sum_eq_zero fun a' _ => ?_
        rw [TauCeti.SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree ((u a').coeff ⟨l.1, h⟩)
          hm, HahnSeries.coeff_zero, zero_smul]
      · rw [dite_eq_right h]
    have hdl : (d : Λ) ∈ D := d.property
    have hcoe : (⟨(d : Λ), hdl⟩ : D) = d := Subtype.ext rfl
    have hg : outSum ((d : Λ), k) m (-1) = bulk' ((d : Λ), k) m :=
      ordinaryFourierSolutionValue_loop_neg_one Y degree exponent hex00 character hchar bulk' hτrep outSum (unitIte_eq_lemma (Λ := Λ) (K := K) Y 1 ▸ hcombo) ((d : Λ), k) m
    have hz1 : outSum ((d : Λ), k) m (-1) =
        ∑ i', ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i') *
          (PowerSeries.coeff 1 ((((desc.mulVec unitVec) i').coeff d).coeff m)).coeff k) • b i' := by
      show (if h : (d : Λ) ∈ D then ∑ i', ((-1 : ℂ) ^
            (TauCeti.oddDegree p m * δ i') *
              (if (-1 : ℤ) ≤ 0 then
                (PowerSeries.coeff (-(-1 : ℤ)).toNat
                  ((((desc.mulVec unitVec) i').coeff ⟨(d : Λ), h⟩).coeff m)).coeff k
              else 0)) • b i' else 0) = _
      rw [dite_eq_left hdl]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [ite_eq_left (by norm_num : (-1 : ℤ) ≤ 0), show (-(-1 : ℤ)).toNat = 1 from rfl, hcoe]
    have hbulk : bulk' ((d : Λ), k) m =
        ∑ a', ((((u a').coeff d).coeff m).coeff k) • b a' := by
      show (if h : (d : Λ) ∈ D then ∑ a', ((((u a').coeff ⟨(d : Λ), h⟩).coeff m).coeff k) • b a'
        else 0) = _
      rw [dite_eq_left hdl]
    rw [hz1, hbulk] at hg
    have h1 : b.repr (∑ i', ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i') *
          (PowerSeries.coeff 1 ((((desc.mulVec unitVec) i').coeff d).coeff m)).coeff k) • b i') i =
        (-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
          (PowerSeries.coeff 1 ((((desc.mulVec unitVec) i).coeff d).coeff m)).coeff k := by
      rw [map_sum, Finset.sum_apply', Finset.sum_eq_single i]
      · rw [map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul,
          mul_one]
      · intro j _ hj
        rw [map_smul, b.repr_self, Finsupp.smul_apply,
          Finsupp.single_eq_of_ne' hj, smul_eq_mul, mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    have h2 : b.repr (∑ a', ((((u a').coeff d).coeff m).coeff k) • b a') i =
        (((u i).coeff d).coeff m).coeff k := by
      rw [map_sum, Finset.sum_apply', Finset.sum_eq_single i]
      · rw [map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul,
          mul_one]
      · intro j _ hj
        rw [map_smul, b.repr_self, Finsupp.smul_apply,
          Finsupp.single_eq_of_ne' hj, smul_eq_mul, mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    have h3 := congrArg (fun v => b.repr v i) hg
    rw [h1, h2] at h3
    have hval : ((p i).val : ZMod 2) = p i := ZMod.natCast_zmod_val (p i)
    have hδm : (δ i : ZMod 2) = ((p i).val : ZMod 2) := (hδ i).trans hval.symm
    have hpp : δ i % 2 = (p i).val % 2 :=
      (ZMod.natCast_eq_natCast_iff' (δ i) (p i).val 2).mp hδm
    have hmod : (TauCeti.oddDegree p m * δ i) % 2 = (TauCeti.oddDegree p m * (p i).val) % 2 := by
      rw [Nat.mul_mod (TauCeti.oddDegree p m) (δ i) 2, Nat.mul_mod (TauCeti.oddDegree p m) ((p i).val) 2,
        hpp]
    have hs : (-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) =
        (-1 : ℂ) ^ (TauCeti.oddDegree p m * (p i).val) := neg_one_pow_eq_of_modEq_two hmod
    calc (PowerSeries.coeff 1 ((((desc.mulVec unitVec) i).coeff d).coeff m)).coeff k
        = (-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
            ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
              (PowerSeries.coeff 1 ((((desc.mulVec unitVec) i).coeff d).coeff m)).coeff k) := by
          rw [← mul_assoc, hss m i, one_mul]
      _ = (-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
            (((u i).coeff d).coeff m).coeff k := by rw [h3]
      _ = (-1 : ℂ) ^ (TauCeti.oddDegree p m * (p i).val) *
            (((u i).coeff d).coeff m).coeff k := by rw [hs]
  have hBu : ∀ (i : K) (k : ℤ), coefPow ((B.mulVec unitVec) i) 0 0 k 1 = 0 := by
    intro i k
    show (PowerSeries.coeff 1 ((((B.mulVec unitVec) i).coeff 0).coeff 0)).coeff k = 0
    let Vmat : Matrix K K R := fun l _ => unitVec l
    have hVentry : ∀ (l j : K), ((Vmat l j).coeff 0).coeff 0 =
        (PowerSeries.C (HahnSeries.single (0 : ℤ) (b.repr 1 l)) : A) := by
      intro l j
      simp only [Vmat, unitVec]
      rw [TauCeti.NovikovSeries.coeff_single_same,
        TauCeti.SuperMvPowerSeries.coeff_zero_C]
    have hVmat_origin : Vmat.map (fun a => TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p (AlgHom.id A A) ((a.coeff 0).coeff 0))) = Vmat := by
      refine Matrix.ext fun l j => ?_
      simp only [Vmat]
      show TauCeti.NovikovSeries.single 0
          (TauCeti.SuperMvPowerSeries.C p (AlgHom.id A A) (((Vmat l j).coeff 0).coeff 0)) =
        Vmat l j
      rw [hVentry l j]
    have hmv : (B * Vmat) i i = (B.mulVec unitVec) i := by
      rw [Matrix.mul_apply]
      simp only [Matrix.mulVec, dotProduct, B, Matrix.map_apply, Vmat]
    have hBcoeff0 : ∀ l, ((B i l).coeff 0).coeff 0 = ((desc i l).coeff 0).coeff 0 := by
      intro l
      simp only [B, Matrix.map_apply, origin, TauCeti.NovikovSeries.coeff_single_same,
        TauCeti.SuperMvPowerSeries.coeff_zero_C]
    have hsum : ((((B * Vmat) i i).coeff 0).coeff 0) =
        ∑ l, ((desc i l).coeff 0).coeff 0 *
          PowerSeries.C (HahnSeries.single (0 : ℤ) (b.repr 1 l)) := by
      have hcoeff := (const_matrix_mul_coeff p energy Vmat B hVmat_origin i i (0 : D)
        (0 : K →₀ ℕ)).2
      rw [hcoeff]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hBcoeff0 l, hVentry l i]
    rw [← hmv, hsum, map_sum, HahnSeries.coeff_sum]
    simp only [PowerSeries.coeff_mul_C, HahnSeries.coeff_mul_single_zero]
    have hcv : (PowerSeries.coeff 1 ((((desc.mulVec unitVec) i).coeff 0).coeff 0)).coeff k =
        ∑ l, (PowerSeries.coeff 1 (((desc i l).coeff 0).coeff 0)).coeff k * b.repr 1 l :=
      constVector_mulVec_coeff p energy (fun j => b.repr 1 j) desc i 0 0 k 1
    rw [← hcv]
    have h11 : (PowerSeries.coeff 1 ((((desc.mulVec unitVec) i).coeff 0).coeff 0)).coeff k = 0 := by
      have h := hW1 i 0 0 k
      rw [map_zero (TauCeti.oddDegree p), zero_mul, pow_zero, one_mul, hu0 i,
        HahnSeries.coeff_zero] at h
      exact h
    rw [h11]
  exact ⟨hB0, hBu, hW0, hW1⟩

end HodgeAtoms
