module

public meta import HodgeAtoms.Blueprint.Attr

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_coefficient_map
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.RingTheory.MvPowerSeries.Rename

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.divisor_character.formal_exp.novikov_exp
import TauCeti.RingTheory.MvPowerSeries.Equiv
import TauCeti.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Algebra.Algebra.Rat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_coefficient_map_public.IsTranslatedEulerCoefficientMap

public section

open scoped MvPowerSeries.WithPiTopology

namespace HodgeAtoms

/-- The exponential of a single divisor variable has the expected factorial coefficient.
Its coefficients are supported on that variable and on the zero Novikov class. -/
private theorem coeff_exp_variable
    {σ M K : Type*} [AddCommMonoid M] [Field K] [CharZero K]
    (energy : M →+ ℝ) (positive : ∀ β : M, β ≠ 0 → 0 < energy β)
    (j : σ) (c : K) (I : σ →₀ ℕ) (β : M)
    [DecidableEq σ] [DecidableEq M] :
    let B := TauCeti.NovikovSeries K M energy
    let f : MvPowerSeries σ B := MvPowerSeries.X j * MvPowerSeries.C (algebraMap K B c)
    ((MvPowerSeries.coeff I (NormedSpace.exp f)).coeff β) =
      if I = Finsupp.single j (I j) ∧ β = 0
      then c ^ I j / ((I j).factorial : K) else 0 := by
  intro B f
  have horigin : (MvPowerSeries.coeff 0 f).coeff 0 = 0 := by
    simp [f, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hpow (k : ℕ) :
      (MvPowerSeries.coeff I (f ^ k)).coeff β =
        if I = Finsupp.single j k ∧ β = 0 then c ^ k else 0 := by
    dsimp only [f]
    rw [mul_pow, ← map_pow, MvPowerSeries.coeff_mul_C, MvPowerSeries.coeff_X_pow]
    by_cases hI : I = Finsupp.single j k
    · by_cases hβ : β = 0
      · subst β
        simp [hI, ← map_pow]
        change ((algebraMap K (TauCeti.NovikovSeries K M energy)) (c ^ k)).coeff 0 = c ^ k
        simp only [TauCeti.NovikovSeries.algebraMap_apply,
          TauCeti.NovikovSeries.coeff_single_same, Algebra.algebraMap_self, RingHom.id_apply]
      · simp [hI, hβ, ← map_pow]
        change ((algebraMap K (TauCeti.NovikovSeries K M energy)) (c ^ k)).coeff β = 0
        rw [TauCeti.NovikovSeries.algebraMap_apply]
        exact TauCeti.NovikovSeries.coeff_single_of_ne hβ _
    · simp [hI]
  obtain ⟨N, hvanish, hsum⟩ := (novikovFormalExp_spec (K := K) energy positive).1 f horigin β I
  have hsingle :
      (MvPowerSeries.coeff I (NormedSpace.exp f)).coeff β =
        (MvPowerSeries.coeff I (f ^ I j)).coeff β * (((I j).factorial : K)⁻¹) := by
    rw [hsum]
    apply Finset.sum_eq_single (I j)
    · intro k _ hk
      have hI : I ≠ Finsupp.single j k := by
        intro h
        have hEval := congrArg (fun exponent : σ →₀ ℕ => exponent j) h
        exact hk (by simpa using hEval.symm)
      simp [hpow, hI]
    · intro h
      simp [hvanish (I j) (Nat.le_of_not_lt (fun hlt => h (Finset.mem_range.mpr hlt)))]
  rw [hsingle, hpow]
  by_cases h : I = Finsupp.single j (I j) ∧ β = 0
  · simp only [ite_eq_left h, div_eq_mul_inv]
  · simp only [ite_eq_right h, zero_mul]

end HodgeAtoms

open MvPowerSeries
open scoped BigOperators MvPowerSeries.WithPiTopology

namespace HodgeAtoms

variable {M K : Type*} [AddCommMonoid M] [Field K] [CharZero K]
variable (energy : M →+ ℝ) (positive : ∀ β : M, β ≠ 0 → 0 < energy β)

private noncomputable def divisorAxis (c : K) : PowerSeries (TauCeti.NovikovSeries K M energy) :=
  PowerSeries.map (algebraMap K (TauCeti.NovikovSeries K M energy))
    (PowerSeries.rescale c (PowerSeries.exp K))

private theorem coeff_divisorAxis (c : K) (n : ℕ) :
    PowerSeries.coeff n (divisorAxis energy c) =
      algebraMap K (TauCeti.NovikovSeries K M energy) (c ^ n / (n.factorial : K)) := by
  simp only [divisorAxis, PowerSeries.coeff_map, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    map_div₀, map_one, map_natCast, mul_one_div]

include positive in
private theorem exp_variable_eq_divisorAxis {σ : Type*} (j : σ) (c : K) :
    let B := TauCeti.NovikovSeries K M energy
    NormedSpace.exp (MvPowerSeries.X j * MvPowerSeries.C (algebraMap K B c)) =
      (divisorAxis energy c).toMvPowerSeries j := by
  classical
  intro B
  apply MvPowerSeries.ext
  intro I
  rw [PowerSeries.coeff_toMvPowerSeries]
  simp only [coeff_divisorAxis]
  apply TauCeti.NovikovSeries.ext
  intro β
  rw [coeff_exp_variable energy positive j c I β]
  by_cases hI : I = Finsupp.single j (I j)
  · rw [ite_eq_left hI]
    by_cases hβ : β = 0
    · subst β
      rw [ite_eq_left ⟨hI, rfl⟩, TauCeti.NovikovSeries.algebraMap_apply,
        TauCeti.NovikovSeries.coeff_single_same, Algebra.algebraMap_self, RingHom.id_apply]
    · rw [ite_eq_right (fun h => hβ h.2), TauCeti.NovikovSeries.algebraMap_apply,
        TauCeti.NovikovSeries.coeff_single_of_ne hβ]
  · rw [ite_eq_right (fun h => hI h.1), ite_eq_right hI, TauCeti.NovikovSeries.coeff_zero]

include positive in
private theorem exp_sum_variables {J σ : Type*} [Fintype J]
    (index : J → σ) (c : J → K) :
    let B := TauCeti.NovikovSeries K M energy
    NormedSpace.exp (∑ j, MvPowerSeries.X (index j) * MvPowerSeries.C (algebraMap K B (c j))) =
      ∏ j, NormedSpace.exp (MvPowerSeries.X (index j) * MvPowerSeries.C (algebraMap K B (c j))) := by
  classical
  intro B
  let f (j : J) : MvPowerSeries σ B :=
    MvPowerSeries.X (index j) * MvPowerSeries.C (algebraMap K B (c j))
  have hOrigin (j : J) : (MvPowerSeries.coeff 0 (f j)).coeff 0 = 0 := by
    simp [f, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hExp := novikovFormalExp_spec (σ := σ) (K := K) energy positive
  have h (s : Finset J) : NormedSpace.exp (∑ j ∈ s, f j) = ∏ j ∈ s, NormedSpace.exp (f j) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty, Finset.prod_empty] using hExp.2.1
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.prod_insert hj, ← ih]
      refine hExp.2.2 _ _ (hOrigin j) ?_
      rw [map_sum, TauCeti.NovikovSeries.coeff_sum]
      exact Finset.sum_eq_zero (fun k _ => hOrigin k)
  exact h Finset.univ

include positive in
/-- Every divisor coefficient is a Novikov constant with the product of factorial coefficients. -/
private theorem coeff_divisor_exp {J : Type*} [Fintype J] (c : J → K) (v : J →₀ ℕ) :
    let B := TauCeti.NovikovSeries K M energy
    MvPowerSeries.coeff v
        (NormedSpace.exp (∑ j, MvPowerSeries.X j * MvPowerSeries.C (algebraMap K B (c j)))) =
      algebraMap K B (∏ j, c j ^ v j / ((v j).factorial : K)) := by
  classical
  dsimp only
  have hExp := exp_sum_variables energy positive (fun j : J => j) c
  dsimp only at hExp
  rw [hExp]
  simp_rw [exp_variable_eq_divisorAxis energy positive]
  rw [PowerSeries.coeff_prod_toMvPowerSeries]
  simp only [coeff_divisorAxis, map_prod]

include positive in
/-- Putting each divisor variable in the full parameter ring renames the same exponential. -/
private theorem exp_divisors_rename {J σ : Type*} [Fintype J] (e : J ↪ σ) (c : J → K) :
    let B := TauCeti.NovikovSeries K M energy
    NormedSpace.exp (∑ j, MvPowerSeries.X (e j) * MvPowerSeries.C (algebraMap K B (c j))) =
      MvPowerSeries.rename e
        (NormedSpace.exp (∑ j, MvPowerSeries.X j * MvPowerSeries.C (algebraMap K B (c j)))) := by
  classical
  dsimp only
  have hExp := exp_sum_variables energy positive (fun j : J => j) c
  dsimp only at hExp
  rw [exp_sum_variables energy positive e c, hExp, map_prod]
  simp only [exp_variable_eq_divisorAxis energy positive,
    MvPowerSeries.rename_toMvPowerSeries]

private theorem eval_polynomial_eq_rename {U σ R B : Type*} [CommSemiring R] [CommSemiring B]
    (e : U ↪ σ) (α : R →+* B) (p : MvPolynomial U R) :
    p.eval₂ (MvPowerSeries.C.comp α) (fun i => MvPowerSeries.X (e i)) =
      MvPowerSeries.rename e ((MvPolynomial.map α p : MvPolynomial U B) : MvPowerSeries U B) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp only [MvPolynomial.eval₂_C, MvPolynomial.map_C, MvPolynomial.coe_C,
      MvPowerSeries.rename_C, RingHom.comp_apply]
  | add p q hp hq =>
    simp only [MvPolynomial.eval₂_add, map_add, MvPolynomial.coe_add, hp, hq]
  | mul_X p i hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul,
      MvPolynomial.map_X, MvPolynomial.coe_mul, MvPolynomial.coe_X, hp,
      MvPowerSeries.rename_X]

include positive in
/-- At the two complementary exponents, the bulk evaluation contributes exactly its polynomial
coefficient and the divisor exponential contributes the factorial product. -/
private theorem coeff_bulk_mul_divisor_exp {U J σ R : Type*} [Fintype J] [CommSemiring R]
    (eU : U ↪ σ) (eJ : J ↪ σ) (hDisjoint : ∀ i j, eU i ≠ eJ j)
    (k : R →+* K) (p : MvPolynomial U R) (c : J → K) (u : U →₀ ℕ) (v : J →₀ ℕ) :
    let B := TauCeti.NovikovSeries K M energy
    let α := (algebraMap K B).comp k
    let bulk := p.eval₂ (MvPowerSeries.C.comp α) (fun i => MvPowerSeries.X (eU i))
    let div := NormedSpace.exp
      (∑ j, MvPowerSeries.X (eJ j) * MvPowerSeries.C (algebraMap K B (c j)))
    MvPowerSeries.coeff (u.embDomain eU + v.embDomain eJ) (bulk * div) =
      algebraMap K B (k (p.coeff u) * ∏ j, c j ^ v j / ((v j).factorial : K)) := by
  intro B α bulk div
  have hBulk := eval_polynomial_eq_rename eU α p
  have hDiv := exp_divisors_rename energy positive eJ c
  change MvPowerSeries.coeff (u.embDomain eU + v.embDomain eJ)
      ((p.eval₂ (MvPowerSeries.C.comp α) (fun i => MvPowerSeries.X (eU i))) *
        NormedSpace.exp (∑ j, MvPowerSeries.X (eJ j) * MvPowerSeries.C (algebraMap K B (c j)))) = _
  rw [hBulk, hDiv, MvPowerSeries.coeff_embDomain_add_embDomain_rename_mul_rename _ _ hDisjoint u v]
  rw [coeff_divisor_exp energy positive c v]
  simp only [MvPolynomial.coeff_coe, MvPolynomial.coeff_map, α, B, RingHom.comp_apply, map_mul]

include positive in
/-- The exact coefficient of one term after inserting its pushed-forward Novikov monomial. -/
private theorem coeff_monomial_mul_bulk_mul_divisor_exp {U J σ R : Type*} [Fintype J] [CommSemiring R]
    (eU : U ↪ σ) (eJ : J ↪ σ) (hDisjoint : ∀ i j, eU i ≠ eJ j)
    (k : R →+* K) (p : MvPolynomial U R) (c : J → K) (u : U →₀ ℕ) (v : J →₀ ℕ)
    (γ : M) (r : K) :
    let B := TauCeti.NovikovSeries K M energy
    let α := (algebraMap K B).comp k
    let bulk := p.eval₂ (MvPowerSeries.C.comp α) (fun i => MvPowerSeries.X (eU i))
    let div := NormedSpace.exp
      (∑ j, MvPowerSeries.X (eJ j) * MvPowerSeries.C (algebraMap K B (c j)))
    MvPowerSeries.coeff (u.embDomain eU + v.embDomain eJ)
        (MvPowerSeries.C (TauCeti.NovikovSeries.single γ r : B) * bulk * div) =
      TauCeti.NovikovSeries.single γ
        (r * (k (p.coeff u) * ∏ j, c j ^ v j / ((v j).factorial : K))) := by
  intro B α bulk div
  have h := coeff_bulk_mul_divisor_exp energy positive eU eJ hDisjoint k p c u v
  change MvPowerSeries.coeff (u.embDomain eU + v.embDomain eJ) (bulk * div) = _ at h
  rw [mul_assoc, MvPowerSeries.coeff_C_mul, h]
  simp only [TauCeti.NovikovSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, TauCeti.NovikovSeries.single_mul_single, add_zero]

private theorem untranslatedExponential {S : Type*} [Ring S] [TopologicalSpace S] [IsTopologicalRing S]
    (c : ℂ →+* S) (a : S) : c (Complex.exp 0) * NormedSpace.exp (a - c 0) =
      NormedSpace.exp a := by
  rw [Complex.exp_zero, map_one, map_zero, sub_zero, one_mul]

private theorem coefficientWithLaurentFactor
    {MY U J σ : Type} [AddCommMonoid MY] [Fintype J]
    (ωY : MY →+ ℝ) (positive : ∀ β : MY, β ≠ 0 → 0 < ωY β)
    (eU : U ↪ σ) (eJ : J ↪ σ) (hDisjoint : ∀ i j, eU i ≠ eJ j)
    (p : MvPolynomial U ℂ) (c : J → ℂ) (u : U →₀ ℕ) (v : J →₀ ℕ) (γ : MY) (n : ℤ) :
    let K := LaurentSeries ℂ
    let B := TauCeti.NovikovSeries K MY ωY
    let k : ℂ →+* K := algebraMap ℂ K
    let coeffB := (algebraMap K B).comp k
    let bulk := p.eval₂ (MvPowerSeries.C.comp coeffB) (fun i => MvPowerSeries.X (eU i))
    let divisor := ∑ j, MvPowerSeries.X (eJ j) * MvPowerSeries.C (coeffB (c j))
    MvPowerSeries.coeff (u.embDomain eU + v.embDomain eJ)
        (MvPowerSeries.C (TauCeti.NovikovSeries.single γ (HahnSeries.single n 1) : B) *
          bulk * NormedSpace.exp divisor) =
      TauCeti.NovikovSeries.single γ
        (HahnSeries.single n (p.coeff u * ∏ j, c j ^ v j / ((v j).factorial : ℂ))) := by
  intro K B k coeffB bulk divisor
  let _ : CharZero K := Algebra.charZero_of_charZero ℂ K
  have h := coeff_monomial_mul_bulk_mul_divisor_exp ωY positive eU eJ hDisjoint
    k p (fun j => k (c j)) u v γ (HahnSeries.single n 1)
  refine h.trans ?_
  congr 1
  have hCast : k (p.coeff u) * ∏ j, k (c j) ^ v j / ((v j).factorial : K) =
      k (p.coeff u * ∏ j, c j ^ v j / ((v j).factorial : ℂ)) := by
    simp only [map_mul, map_prod, map_div₀, map_pow, map_natCast]
  rw [hCast]
  let a := p.coeff u * ∏ j, c j ^ v j / ((v j).factorial : ℂ)
  change (HahnSeries.single n (1 : ℂ) : LaurentSeries ℂ) *
      algebraMap ℂ (LaurentSeries ℂ) a = HahnSeries.single n a
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.single_mul_single,
    add_zero, one_mul]

private theorem support_andSum {M A : Type*} [AddCommMonoid A]
    {support : Set M} (hSupport : support.Finite) (actual raw : M → A)
    (hActual : ∀ δ, actual δ = support.indicator raw δ) :
    {δ | actual δ ≠ 0}.Finite ∧ (∑ᶠ δ ∈ support, raw δ) = ∑ᶠ δ, actual δ := by
  refine ⟨hSupport.subset ?_, ?_⟩
  · intro δ hδ
    by_contra hOutside
    exact hδ ((hActual δ).trans (Set.indicator_of_notMem hOutside raw))
  · rw [finsum_mem_def]
    exact finsum_congr (fun δ => (hActual δ).symm)

/-- Splitting a multidegree into the two variable blocks of the existing index equivalence. -/
private theorem splitFullBulkExponent {U J σ : Type} (e : U ⊕ J ≃ σ)
    (I : σ →₀ ℕ) : ∃ (u : U →₀ ℕ) (v : J →₀ ℕ),
      I = u.embDomain (Function.Embedding.inl.trans e.toEmbedding) +
        v.embDomain (Function.Embedding.inr.trans e.toEmbedding) := by
  let x := (Finsupp.domCongr e).symm I
  let uv := Finsupp.sumFinsuppAddEquivProdFinsupp x
  have hx := Finsupp.sumFinsuppAddEquivProdFinsupp.symm_apply_apply x
  change Finsupp.sumElim uv.1 uv.2 = x at hx
  rw [Finsupp.sumElim_eq_add] at hx
  have hxEmb : uv.1.embDomain Function.Embedding.inl + uv.2.embDomain Function.Embedding.inr = x := by
    rw [Finsupp.embDomain_eq_mapDomain, Finsupp.embDomain_eq_mapDomain]
    change Finsupp.mapDomain Sum.inl uv.1 + Finsupp.mapDomain Sum.inr uv.2 = x
    exact hx
  have hDom (y : U ⊕ J →₀ ℕ) : (Finsupp.domCongr e) y = y.embDomain e.toEmbedding := by
    simp only [Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain,
      Finsupp.embDomain_eq_mapDomain, Equiv.coe_toEmbedding]
  refine ⟨uv.1, uv.2, ?_⟩
  calc
    I = (Finsupp.domCongr e) x := ((Finsupp.domCongr e).apply_symm_apply I).symm
    _ = _ := by
      rw [← hxEmb, map_add, hDom, hDom, Finsupp.embDomain_trans_apply, Finsupp.embDomain_trans_apply]

/-- The existing source fiber formula certifies the same homomorphism for the translated
coefficient-map interface when the divisor coordinates have zero constant term. -/
private theorem certifyUntranslatedSource
    {M MY U J σ : Type} [AddCommMonoid M] [AddCommMonoid MY] [Fintype J]
    (ω : M →+ ℝ) (ωY : MY →+ ℝ) (positive : ∀ β : MY, β ≠ 0 → 0 < ωY β)
    (R : Subring (TauCeti.NovikovSeries (MvPowerSeries U ℂ) M ω))
    (push : M →+ MY) (exponent : M →+ ℤ) (pairing : J → M →+ ℂ)
    (eU : U ↪ σ) (eJ : J ↪ σ) (hDisjoint : ∀ i j, eU i ≠ eJ j)
    (hSplit : ∀ I : σ →₀ ℕ, ∃ (u : U →₀ ℕ) (v : J →₀ ℕ),
      I = u.embDomain eU + v.embDomain eJ)
    (ψ : R →+* MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY))
    (hPolynomial : ∀ (f : R) (δ : M),
      ∃ p : MvPolynomial U ℂ, (p : MvPowerSeries U ℂ) = f.1.coeff δ)
    (hFiber : ∀ (f : R) (β : MY) (u : U →₀ ℕ) (v : J →₀ ℕ),
      let support := {δ : M | push δ = β ∧ MvPowerSeries.coeff u (f.1.coeff δ) ≠ 0}
      support.Finite ∧
        (MvPowerSeries.coeff (u.embDomain eU + v.embDomain eJ) (ψ f)).coeff β =
          ∑ᶠ δ ∈ support, HahnSeries.single (exponent δ)
            (MvPowerSeries.coeff u (f.1.coeff δ) *
              ∏ j, (pairing j δ) ^ v j / ((v j).factorial : ℂ))) :
    IsTranslatedEulerCoefficientMap ω ωY R push exponent pairing
      (fun i => MvPowerSeries.X (eU i)) (fun j => MvPowerSeries.X (eJ j)) 0 ψ := by
  classical
  have hOrigin (j : J) :
      (MvPowerSeries.constantCoeff (MvPowerSeries.X (eJ j) :
        MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY))).coeff 0 =
        algebraMap ℂ (LaurentSeries ℂ) 0 := by
    simp only [MvPowerSeries.constantCoeff_X, TauCeti.NovikovSeries.coeff_zero, map_zero]
  refine ⟨hPolynomial, hOrigin,
    translatedDivisorExpSummable ωY positive pairing (fun j => MvPowerSeries.X (eJ j)) 0 hOrigin,
    ?_⟩
  · intro coeffB f p hp I β c d E term
    obtain ⟨u, v, rfl⟩ := hSplit I
    let support := {δ : M | push δ = β ∧ MvPowerSeries.coeff u (f.1.coeff δ) ≠ 0}
    let scalar := fun δ => MvPowerSeries.coeff u (f.1.coeff δ) *
      ∏ j, (pairing j δ) ^ v j / ((v j).factorial : ℂ)
    let fiberTerm := fun δ => HahnSeries.single (exponent δ) (scalar δ)
    have hCoeff (δ : M) : (p δ).coeff u = MvPowerSeries.coeff u (f.1.coeff δ) := by
      rw [← hp δ, MvPolynomial.coeff_coe]
    have hSeries (δ : M) : MvPowerSeries.coeff (u.embDomain eU + v.embDomain eJ) (term δ) =
        TauCeti.NovikovSeries.single (push δ) (fiberTerm δ) := by
      have hConstant : c δ = 0 := by
        simp [c]
      have hExp : E δ = NormedSpace.exp (d δ) := by
        rw [show E δ = (MvPowerSeries.C.comp coeffB) (Complex.exp (c δ)) *
          NormedSpace.exp (d δ - (MvPowerSeries.C.comp coeffB) (c δ)) from rfl, hConstant]
        exact untranslatedExponential (MvPowerSeries.C.comp coeffB) (d δ)
      simp only [term, hExp]
      have h := coefficientWithLaurentFactor ωY positive eU eJ hDisjoint
        (p δ) (fun j => pairing j δ) u v (push δ) (exponent δ)
      simpa only [fiberTerm, scalar, hCoeff] using h
    have hTerm (δ : M) :
        (MvPowerSeries.coeff (u.embDomain eU + v.embDomain eJ) (term δ)).coeff β =
          support.indicator fiberTerm δ := by
      rw [hSeries]
      by_cases hpush : push δ = β
      · by_cases hnonzero : MvPowerSeries.coeff u (f.1.coeff δ) ≠ 0
        · simp [support, hpush, hnonzero, TauCeti.NovikovSeries.coeff_single_same]
        · have hzero : MvPowerSeries.coeff u (f.1.coeff δ) = 0 := not_ne_iff.mp hnonzero
          simp [support, hpush, hzero, fiberTerm, scalar]
      · simp [support, hpush, Ne.symm hpush, TauCeti.NovikovSeries.coeff_single_of_ne]
    obtain ⟨hFinite, hCoeffSum⟩ := hFiber f β u v
    have hSum := support_andSum hFinite _ fiberTerm hTerm
    exact ⟨hSum.1, hCoeffSum.trans hSum.2⟩

/-- Rename the same raw source substitution along the full bulk equivalence, preserving
injectivity and certifying its translated coefficient interface at zero divisor translation. -/
@[blueprint "rename_source_coefficient_map"]
theorem certifyRenamedRawSource
    {M MY U J σ : Type} [AddCommMonoid M] [AddCommMonoid MY] [Fintype J]
    (ω : M →+ ℝ) (ωY : MY →+ ℝ) (positive : ∀ β : MY, β ≠ 0 → 0 < ωY β)
    (R : Subring (TauCeti.NovikovSeries (MvPowerSeries U ℂ) M ω))
    (push : M →+ MY) (degree : M →+ ℤ) (N : ℕ) (pairing : J → M →+ ℚ)
    (e : U ⊕ J ≃ σ)
    (ψ₀ : R →+* MvPowerSeries (U ⊕ J)
      (TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY))
    (hInjective : Function.Injective ψ₀)
    (hPolynomial : ∀ (f : R) (δ : M),
      ∃ p : MvPolynomial U ℂ, (p : MvPowerSeries U ℂ) = f.1.coeff δ)
    (hRaw : ∀ (f : R) (β : MY) (u : U →₀ ℕ) (v : J →₀ ℕ),
      let support := {δ : M | push δ = β ∧ MvPowerSeries.coeff u (f.1.coeff δ) ≠ 0}
      support.Finite ∧
        (MvPowerSeries.coeff
          (u.embDomain Function.Embedding.inl + v.embDomain Function.Embedding.inr)
          (ψ₀ f)).coeff β =
          ∑ᶠ δ ∈ support, HahnSeries.single ((N : ℤ) * degree δ)
            (MvPowerSeries.coeff u (f.1.coeff δ) *
              ∏ j, (pairing j δ : ℂ) ^ v j / ((v j).factorial : ℂ))) :
    let B := TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY
    let eU : U ↪ σ := Function.Embedding.inl.trans e.toEmbedding
    let eJ : J ↪ σ := Function.Embedding.inr.trans e.toEmbedding
    let pairingC (j : J) : M →+ ℂ := (Rat.castHom ℂ).toAddMonoidHom.comp (pairing j)
    let ψ := (MvPowerSeries.renameEquiv B e).toRingEquiv.toRingHom.comp ψ₀
    Function.Injective ψ ∧ IsTranslatedEulerCoefficientMap ω ωY R push (N • degree) pairingC
      (fun i => MvPowerSeries.X (eU i)) (fun j => MvPowerSeries.X (eJ j)) 0 ψ := by
  intro B eU eJ pairingC ψ
  have hψ : Function.Injective ψ := by
    change Function.Injective (fun f => MvPowerSeries.renameEquiv B e (ψ₀ f))
    exact (MvPowerSeries.renameEquiv B e).injective.comp hInjective
  have hDisjoint (i : U) (j : J) : eU i ≠ eJ j := by
    intro h
    change e (Sum.inl i) = e (Sum.inr j) at h
    exact Sum.inl_ne_inr (e.injective h)
  have hDegree (δ : M) : (N • degree) δ = (N : ℤ) * degree δ := by
    change N • degree δ = _
    rw [nsmul_eq_mul]
  have hPairing (j : J) (δ : M) : pairingC j δ = (pairing j δ : ℂ) := by
    change (Rat.castHom ℂ) (pairing j δ) = _
    rw [Rat.coe_castHom]
  refine ⟨hψ, certifyUntranslatedSource ω ωY positive R push (N • degree) pairingC
    eU eJ hDisjoint (splitFullBulkExponent e) ψ hPolynomial ?_⟩
  intro f β u v
  have hIndex :
      Finsupp.embDomain e.toEmbedding
        (u.embDomain Function.Embedding.inl + v.embDomain Function.Embedding.inr) =
        u.embDomain eU + v.embDomain eJ := by
    simp only [Finsupp.embDomain_add, Finsupp.embDomain_trans_apply, eU, eJ]
  have hCoeff : MvPowerSeries.coeff (u.embDomain eU + v.embDomain eJ) (ψ f) =
      MvPowerSeries.coeff
        (u.embDomain Function.Embedding.inl + v.embDomain Function.Embedding.inr) (ψ₀ f) := by
    rw [← hIndex]
    change MvPowerSeries.coeff _ (MvPowerSeries.rename e.toEmbedding (ψ₀ f)) = _
    exact MvPowerSeries.coeff_embDomain_rename e.toEmbedding (ψ₀ f)
      (u.embDomain Function.Embedding.inl + v.embDomain Function.Embedding.inr)
  obtain ⟨hFinite, hValue⟩ := hRaw f β u v
  refine ⟨hFinite, ?_⟩
  rw [hCoeff]
  simpa only [hDegree, hPairing] using hValue

end HodgeAtoms
