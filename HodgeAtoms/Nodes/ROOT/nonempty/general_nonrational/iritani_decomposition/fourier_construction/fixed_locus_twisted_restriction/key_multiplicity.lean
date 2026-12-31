module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FieldSimp

public section
namespace HodgeAtoms
open Finset
open scoped Classical

/-- Reordering the flags of one rooted map acts transitively on its ordered
keys. Even repeated unmarked branches are counted with the correct multiplicity. -/
theorem bigJFixed_key_multiplicity {C Γ : Type} {s m : ℕ} (e : C)
    (σ : Fin m → Fin s) (d : Fin s → Γ) :
    let key := fun π : Equiv.Perm (Fin s) =>
      (⟨s,e,π ∘ σ,d ∘ π.symm⟩ : Σ t : ℕ, C × (Fin m → Fin t) × (Fin t → Γ))
    let K := univ.image key
    ∀ g ∈ K,
      K.card * #{π | key π = g} = s.factorial ∧
        (K.card : ℂ)⁻¹ = ((s.factorial : ℂ)⁻¹ * (#{π | key π = g} : ℂ)) := by
  intro key K g hg
  have hc (z) (hz : z ∈ K) : #{π | key π = z} = #{π | key π = g} := by
    obtain ⟨u,_,rfl⟩ := mem_image.mp hz
    obtain ⟨v,_,rfl⟩ := mem_image.mp hg
    let p := v * u⁻¹
    have act (r : Equiv.Perm (Fin s)) :
        (key (p * r) = key v) ↔ key r = key u := by
      have hv : v = p * u := by simp [p]
      conv_lhs => rhs; rw [hv]
      simp only [key,Sigma.mk.injEq,heq_eq_eq,true_and,Prod.mk.injEq]
      constructor
      · rintro ⟨a,b⟩
        refine ⟨funext fun j => p.injective (congrFun a j), funext fun i => ?_⟩
        have h : d (r.symm (p.symm (p i))) = d (u.symm (p.symm (p i))) := congrFun b (p i)
        rwa [p.symm_apply_apply] at h
      · rintro ⟨a,b⟩
        exact ⟨funext fun j => congrArg p (congrFun a j),funext fun i => congrFun b (p.symm i)⟩
    refine card_equiv (Equiv.mulLeft p) fun r => ?_
    simp only [mem_filter,mem_univ,true_and]
    exact (act r).symm
  have h : K.card * #{π | key π = g} = s.factorial := by
    calc
      _ = ∑ z ∈ K, #{π | key π = z} := by
        rw [sum_congr rfl hc,sum_const,smul_eq_mul]
      _ = _ := by
        rw [sum_card_fiberwise_eq_card_filter]
        have hk (r) : key r ∈ K := mem_image_of_mem _ (mem_univ _)
        simp [hk,Fintype.card_perm]
  refine ⟨h,?_⟩
  have hn : (s.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero s
  have he : (K.card : ℂ) * (#{π | key π = g} : ℂ) = s.factorial := by exact_mod_cast h
  have hk : (K.card : ℂ) ≠ 0 := left_ne_zero_of_mul (he.symm ▸ hn)
  field_simp
  exact he.symm

end HodgeAtoms
