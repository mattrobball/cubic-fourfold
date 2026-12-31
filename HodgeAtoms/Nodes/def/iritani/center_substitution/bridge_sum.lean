module

public import HodgeAtoms.Nodes.«def».iritani.center_substitution.substitution_kernel
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.LaurentSeries
import HodgeAtoms.Nodes.«def».iritani.center_substitution.finite_support
import TauCeti.Algebra.BigOperators.Finprod

public section

open scoped Classical

namespace HodgeAtoms

variable (D : CenterSubstitutionData.{0}) {DZ H : Type} (e : DZ → D.ZG) (he : Function.Injective e)
    (hrange : ∀ y, y ∈ D.DZc ↔ ∃ d, e d = y) [Ring H] [Algebra ℂ H]
    (J : DZ → (D.B →₀ ℕ) → ℤ → LaurentPolynomial H)
    (hodd : ∀ d m, (∃ b, Odd (D.labelDegree b) ∧ 1 < m b) → ∀ p, J d m p = 0)
    (horder : ∀ d, ∃ c : ℤ, ∀ m p k, (J d m p).coeff k ≠ 0 →
      k ≤ m.sum (fun b n => (n : ℤ) * D.kOf b) + c)
    (input : DZ → (D.B →₀ ℕ) → LaurentSeries (LaurentPolynomial H))
    (hinput : ∀ d m k p, ((input d m).coeff (-k)).coeff p = (J d m (p + 1)).coeff k)

include hodd hinput in
/-- The input vanishes at a repeated odd letter. -/
theorem CenterSubstitutionData.input_of_repeated (d : DZ) (m : D.B →₀ ℕ)
    (h : ∃ b, Odd (D.labelDegree b) ∧ 1 < m b) : input d m = 0 := by
  refine HahnSeries.ext (funext fun k => AddMonoidAlgebra.ext (Finsupp.ext fun p => ?_))
  have h1 := hinput d m (-k) p
  rw [neg_neg, hodd d m h] at h1
  exact h1

include horder hinput in
/-- The powers of `1/λ` in the input are bounded below by the powers carried by the letters. -/
theorem CenterSubstitutionData.input_order (d : DZ) : ∃ c : ℤ, ∀ m k, (input d m).coeff k ≠ 0 →
    -k ≤ m.sum (fun b n => (n : ℤ) * D.kOf b) + c := by
  obtain ⟨c, hc⟩ := horder d
  refine ⟨c, fun m k hk => ?_⟩
  obtain ⟨p, hp⟩ : ∃ p, ((input d m).coeff k).coeff p ≠ 0 := by
    by_contra h
    push Not at h
    exact hk (AddMonoidAlgebra.ext (Finsupp.ext fun p => h p))
  refine hc m (p + 1) (-k) ?_
  rw [← hinput, neg_neg]
  exact hp

include he hrange hodd horder hinput in
/-- From the identity of all coefficients in `z` and `λ` to the identity of the coefficients in `λ`,
over the group of curve classes of the center, with its finite support. -/
theorem CenterSubstitutionData.bridge_of_components
    (series : D.DW → (D.BW →₀ ℕ) → LaurentSeries (LaurentPolynomial H))
    (l : D.Lam) (hl : l ∈ D.Eff) (m : D.BW →₀ ℕ) (hm : ∀ j, Odd (D.θW j) → m j ≤ 1)
    (h : ∀ p a : ℤ, ∑ d ∈ (D.hfincoord l).toFinset, ((series d m).coeff (-a)).coeff (p - 1) =
      ∑ᶠ x : DZ × (D.B →₀ ℕ), D.kappa (e x.1) x.2 (l, m) • (J x.1 x.2 p).coeff a) (k : ℤ) :
    (Function.support fun x : D.ZG × (D.B →₀ ℕ) =>
        D.kappa x.1 x.2 (l, m) • (Function.extend e input 0 x.1 x.2).coeff k).Finite ∧
      ∑ d ∈ (D.hfincoord l).toFinset, (series d m).coeff k =
        ∑ᶠ x : D.ZG × (D.B →₀ ℕ),
          D.kappa x.1 x.2 (l, m) • (Function.extend e input 0 x.1 x.2).coeff k := by
  have hex : ∀ d, Function.extend e input 0 (e d) = input d := fun d => he.extend_apply _ _ _
  have hfin := D.finite_support_kappa (fun dZ m => (Function.extend e input 0 dZ m).coeff k ≠ 0)
    (-k) (fun dZ hdZ m => by
      rw [Function.extend_apply' _ _ _ fun h => hdZ ((hrange dZ).mpr h)]
      exact not_not.mpr rfl)
    (fun dZ m hb => by
      by_cases hd : ∃ d, e d = dZ
      · obtain ⟨d, rfl⟩ := hd
        rw [hex, D.input_of_repeated J hodd input hinput d m hb]
        exact not_not.mpr rfl
      · rw [Function.extend_apply' _ _ _ hd]
        exact not_not.mpr rfl)
    (fun dZ hdZ => by
      obtain ⟨d, rfl⟩ := (hrange dZ).mp hdZ
      rw [hex]
      obtain ⟨c, hc⟩ := D.input_order J horder input hinput d
      exact ⟨c, fun m => hc m k⟩) l hl m hm
  have hsub : (Function.support fun x : D.ZG × (D.B →₀ ℕ) =>
      D.kappa x.1 x.2 (l, m) • (Function.extend e input 0 x.1 x.2).coeff k) ⊆ hfin.toFinset := by
    intro x hx
    rw [Set.Finite.coe_toFinset]
    exact ⟨fun h0 => hx (by dsimp only; rw [h0, zero_smul]),
      fun h0 => hx (by dsimp only; rw [h0, smul_zero])⟩
  refine ⟨hfin.toFinset.finite_toSet.subset hsub, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsub]
  refine AddMonoidAlgebra.ext (Finsupp.ext fun p => ?_)
  rw [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    Finsupp.finsetSum_apply]
  have h1 := h (p + 1) (-k)
  rw [neg_neg, add_sub_cancel_right] at h1
  refine h1.trans ?_
  have hinj : Function.Injective (Prod.map e (id : (D.B →₀ ℕ) → (D.B →₀ ℕ))) :=
    he.prodMap Function.injective_id
  have h2 := TauCeti.finsum_comp_eq_of_injective hinj (fun x : D.ZG × (D.B →₀ ℕ) =>
    D.kappa x.1 x.2 (l, m) • ((Function.extend e input 0 x.1 x.2).coeff k).coeff p) (by
      rintro ⟨dZ, m'⟩ hx
      dsimp only
      have hn : ¬ ∃ d, e d = dZ := fun ⟨d, hd⟩ => hx ⟨(d, m'), Prod.ext hd rfl⟩
      rw [Function.extend_apply' _ _ _ hn]
      exact smul_zero _)
  refine Eq.trans (finsum_congr fun x => ?_) (h2.trans ?_)
  · dsimp only [Prod.map_fst, Prod.map_snd, id]
    rw [hex, ← hinput, neg_neg]
  · refine (finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ fun x hx => hsub fun h0 => hx ?_).trans
      (Finset.sum_congr rfl fun x _ => ?_)
    · dsimp only at h0 ⊢
      rw [← Finsupp.smul_apply, ← AddMonoidAlgebra.coeff_smul, h0]
      rfl
    · rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply]

end HodgeAtoms
