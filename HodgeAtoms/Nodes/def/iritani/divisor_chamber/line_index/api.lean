module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_bigj_translation
import all HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_bigj_translation
import Mathlib.Tactic

public section
open scoped Classical
namespace HodgeAtoms

/-- Splitting exponents into the polynomial and exterior parts works exactly
when no odd variable occurs twice. -/
theorem lineBulkIndex {I : Type} [LinearOrder I] (degree : I → ℕ)
    (U : Finset (I ×ₗ (ℕ ×ₗ ℤ))) (m : ↥U →₀ ℕ) :
    let w := bulkWeightOfFinset degree U
    let bad := ∃ b : ↥U, Odd ((degree (ofLex b.1).1 : ℤ)) ∧ 1 < m b
    ∃ (e : {u // Even (w u)} →₀ ℕ) (s : Finset {u // Odd (w u)}),
      (¬ bad → (∀ u h, e ⟨u,h⟩ = m u) ∧
        ∀ u h, m u = if (⟨u,h⟩ : {u // Odd (w u)}) ∈ s then 1 else 0) ∧
      ∀ (e' : {u // Even (w u)} →₀ ℕ) (s' : Finset {u // Odd (w u)}),
        (∀ u h, e' ⟨u,h⟩ = m u) →
        (∀ u h, m u = if (⟨u,h⟩ : {u // Odd (w u)}) ∈ s' then 1 else 0) →
        ¬ bad ∧ e = e' ∧ s = s' := by
  intro w bad
  have hodd (u : ↥U) : Odd (w u) ↔ Odd ((degree (ofLex u.1).1 : ℤ)) := by
    unfold w
    rw [bulkWeightOfFinset_apply,bulkCls,Int.odd_iff,Int.odd_iff]
    omega
  let e : {u // Even (w u)} →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun u => m u.1)
  let s : Finset {u // Odd (w u)} := Finset.univ.filter fun u => m u.1 = 1
  have he (u : ↥U) (h : Even (w u)) : e ⟨u,h⟩ = m u := by simp [e]
  refine ⟨e,s,fun h => ⟨he,?_⟩,?_⟩
  · intro u hu
    have hle : ¬ 1 < m u := fun hm => h ⟨u,(hodd u).mp hu,hm⟩
    simp only [s,Finset.mem_filter,Finset.mem_univ,true_and]
    split <;> omega
  · intro e' s' he' hs'
    refine ⟨?_,?_,?_⟩
    · rintro ⟨u,hu,hlt⟩
      rw [hs' u ((hodd u).mpr hu)] at hlt
      split at hlt <;> omega
    · ext u
      exact (he u.1 u.2).trans (he' u.1 u.2).symm
    · ext u
      simp only [s,Finset.mem_filter,Finset.mem_univ,true_and,hs' u.1 u.2,Subtype.coe_eta]
      split <;> simp_all
end HodgeAtoms
