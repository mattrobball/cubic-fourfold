module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.concrete_coefficients.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.product_coefficients.bounded_prodlist

/-!
The signed coefficient functional at the exponent of a bulk monomial is the coefficient of that
monomial times the ordering sign of its odd variables.
-/

public section

open scoped BigOperators TensorProduct DirectSum

set_option quotPrecheck false
set_option autoImplicit false

namespace HodgeAtoms

open BlowupCoefficientRings

local notation "Pos" => {n : ℕ // 0 < n}
local notation "Idx[" d "]" =>
  (({a : Pos // Even (d a)} →₀ ℕ) × Finset {a : Pos // Odd (d a)})
local notation "expo[" enum "," ν "]" =>
  ((Prod.fst ν).sum (fun n k => Finsupp.single (enum (Subtype.val n)) k) +
    ∑ n ∈ Prod.snd ν, Finsupp.single (enum (Subtype.val n)) 1)
local notation "sign[" w "," enum "," ν "]" =>
  bulkKoszulSign w (List.map (fun n => enum (Subtype.val n)) (Finset.sort (Prod.snd ν))).get

private theorem exponent_even {J : Type} {d : Pos → ℕ} (enum : Pos ≃ J) (ν : Idx[d])
    (n : {a : Pos // Even (d a)}) : (expo[enum,ν] : J →₀ ℕ) (enum n.val) = ν.1 n := by
  classical
  have h1 : (ν.1.sum fun a k => (Finsupp.single (enum a.val) k : J →₀ ℕ)) (enum n.val) = ν.1 n := by
    rw [Finsupp.sum_apply, Finsupp.sum_eq_single n]
    · exact Finsupp.single_eq_same
    · intro b _ hb
      exact Finsupp.single_eq_of_ne fun h => hb (Subtype.ext (enum.injective h)).symm
    · intro _
      simp
  have h2 : (∑ a ∈ ν.2, (Finsupp.single (enum a.val) 1 : J →₀ ℕ)) (enum n.val) = 0 := by
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun a _ => Finsupp.single_eq_of_ne fun h => ?_
    have h' : n.val = a.val := enum.injective h
    exact (Nat.not_even_iff_odd.mpr a.2) (h' ▸ n.2)
  rw [Finsupp.add_apply, h1, h2, add_zero]

private theorem exponent_odd {J : Type} {d : Pos → ℕ} (enum : Pos ≃ J) (ν : Idx[d])
    (n : {a : Pos // Odd (d a)}) [Decidable (n ∈ ν.2)] :
    (expo[enum,ν] : J →₀ ℕ) (enum n.val) = if n ∈ ν.2 then 1 else 0 := by
  classical
  have h1 : (ν.1.sum fun a k => (Finsupp.single (enum a.val) k : J →₀ ℕ)) (enum n.val) = 0 := by
    rw [Finsupp.sum_apply, Finsupp.sum]
    refine Finset.sum_eq_zero fun a _ => Finsupp.single_eq_of_ne fun h => ?_
    have h' : n.val = a.val := enum.injective h
    exact (Nat.not_even_iff_odd.mpr n.2) (h' ▸ a.2)
  have h2 : (∑ a ∈ ν.2, (Finsupp.single (enum a.val) 1 : J →₀ ℕ)) (enum n.val) =
      if n ∈ ν.2 then 1 else 0 := by
    rw [Finsupp.finsetSum_apply]
    have hne : ∀ a : {a : Pos // Odd (d a)}, a ≠ n →
        (Finsupp.single (enum a.val) 1 : J →₀ ℕ) (enum n.val) = 0 := fun a h =>
      Finsupp.single_eq_of_ne fun h' => h (Subtype.ext (enum.injective h')).symm
    by_cases hn : n ∈ ν.2
    · rw [ite_eq_left hn, Finset.sum_eq_single n (fun a _ h => hne a h) (fun h => absurd hn h)]
      exact Finsupp.single_eq_same
    · rw [ite_eq_right hn]
      exact Finset.sum_eq_zero fun a ha => hne a fun h => hn (h ▸ ha)
  rw [Finsupp.add_apply, h1, h2, zero_add]

/-- The exponent of a bulk monomial contains no repeated odd variable. -/
theorem finiteSlice_exponent_le_one {J : Type} {d : Pos → ℕ} (enum : Pos ≃ J) (ν : Idx[d]) (j : J)
    (hj : Odd (d (enum.symm j))) : (expo[enum,ν] : J →₀ ℕ) j ≤ 1 := by
  classical
  have h := exponent_odd enum ν ⟨enum.symm j, hj⟩
  rw [show enum (enum.symm j) = j from enum.apply_symm_apply j] at h
  rw [h]
  split_ifs <;> simp

/-- Every exponent without a repeated odd variable is the exponent of a bulk monomial. -/
theorem finiteSlice_exponent_surjective {J : Type} {d : Pos → ℕ} (enum : Pos ≃ J) (m : J →₀ ℕ)
    (hm : ∀ j, Odd (d (enum.symm j)) → m j ≤ 1) : ∃ ν : Idx[d], (expo[enum,ν] : J →₀ ℕ) = m := by
  classical
  refine ⟨(Finsupp.subtypeDomain (fun j => Even (d j)) (Finsupp.equivMapDomain enum.symm m),
    Finset.subtype (fun j => Odd (d j)) (Finsupp.equivMapDomain enum.symm m).support), ?_⟩
  ext a
  obtain ⟨n, rfl⟩ := enum.surjective a
  rcases Nat.even_or_odd (d n) with hn | hn
  · rw [exponent_even enum _ ⟨n, hn⟩]
    simp [Finsupp.equivMapDomain_apply]
  · rw [exponent_odd enum _ ⟨n, hn⟩]
    have h1 : m (enum n) ≤ 1 := hm (enum n) (by rwa [enum.symm_apply_apply])
    by_cases h0 : m (enum n) = 0
    · simp [Finsupp.equivMapDomain_apply, h0]
    · have h2 : m (enum n) = 1 := by omega
      simp [Finsupp.equivMapDomain_apply, h2]

/-- The signed coefficient functional at the exponent of a bulk monomial. -/
theorem finiteSlice_signed_exponent
    {du : ℤ} (laur : LaurentGradedCompletionData ℂ 2 du)
    {M Λ : Type} [AddCommMonoid M] [AddCommGroup Λ]
    {degM : M →+ ℤ} {wt : M →+ ℝ} {d : Pos → ℕ}
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
      M inferInstance degM wt d)
    {A : Type} [Ring A] [Algebra ℂ A] :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∀ (e : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
      {J : Type} [LinearOrder J] (val : M → Λ) (_hval : Function.Injective val) (enum : Pos ≃ J)
      (θ : J → ℤ) (_hθ : ∀ n, θ (enum n) = 2 - (d n : ℤ))
      (z : ℕ) (β : M) (k : ℤ) (ν : Idx[d]) (x : A),
      productCoeffLinear laur data e val enum.symm z (val β, k) expo[enum,ν] x =
        (sign[θ,enum,ν] : ℂ) *
          laur.presentation.coefficient z k (coneBulkCoefficient data β ν (e x)) := by
  classical
  let _ : CommRing laur.1 := laur.2.1
  let _ : Algebra ℂ laur.1 := laur.2.2.1
  intro e J _ val hval enum θ hθ z β k ν x
  have hr : (val β, k).1 ∈ Set.range val := ⟨β, rfl⟩
  have hc : Classical.choose hr = β := hval (Classical.choose_spec hr)
  have hg : ¬ ∃ j, Odd (d (enum.symm j)) ∧ 1 < (expo[enum,ν] : J →₀ ℕ) j := by
    rintro ⟨j, hj, hlt⟩
    exact absurd (finiteSlice_exponent_le_one enum ν j hj) (by omega)
  have hν : ((Finsupp.domCongr enum.symm (expo[enum,ν] : J →₀ ℕ)).subtypeDomain
        (fun b => Even (d b)),
      (Finsupp.domCongr enum.symm (expo[enum,ν] : J →₀ ℕ)).support.subtype
        (fun b => Odd (d b))) = ν := by
    refine Prod.ext (Finsupp.ext fun n => ?_) (Finset.ext fun n => ?_)
    · refine Eq.trans ?_ (exponent_even enum ν n)
      rfl
    · rw [Finset.mem_subtype, Finsupp.mem_support_iff]
      have h := exponent_odd enum ν n
      change (expo[enum,ν] : J →₀ ℕ) (enum n.val) ≠ 0 ↔ n ∈ ν.2
      rw [h]
      split_ifs with hn <;> simp [hn]
  have hs := bulkKoszulSign_enum_eq d enum.symm θ
    (fun j => by rw [← hθ, enum.apply_symm_apply]) ν
  rw [productCoeffLinear_apply, productCoeffFun_eq]
  dsimp only
  rw [dite_eq_left hr, ite_eq_right hg, hν, hc]
  congr 2

end HodgeAtoms
