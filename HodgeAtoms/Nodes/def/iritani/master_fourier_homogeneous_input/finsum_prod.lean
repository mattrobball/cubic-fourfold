module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

public section

namespace HodgeAtoms

/-- A finite double `finsum` is the `finsum` over the product index. -/
@[blueprint "master_fourier_homogeneous_input_finsum_prod"]
theorem finsum_prod_of_hasFiniteSupport {α β M : Type*} [AddCommMonoid M] (F : α × β → M)
    (hF : Function.HasFiniteSupport F) :
    (∑ᶠ a, ∑ᶠ b, F (a, b)) = ∑ᶠ p, F p := by
  classical
  have hsupp_fst : Function.support (fun a => ∑ᶠ b, F (a, b)) ⊆
      Prod.fst '' Function.support F := by
    intro a ha
    rw [Function.mem_support] at ha
    by_contra hcon
    apply ha
    apply finsum_eq_zero_of_forall_eq_zero
    intro b
    by_contra hb
    exact hcon ⟨(a, b), hb, rfl⟩
  have hA : Function.HasFiniteSupport (fun a => ∑ᶠ b, F (a, b)) :=
    Set.Finite.subset (Set.Finite.image Prod.fst hF) hsupp_fst
  have hB : ∀ a, Function.HasFiniteSupport (fun b => F (a, b)) := by
    intro a
    apply Set.Finite.subset (Set.Finite.image Prod.snd hF)
    intro b hb
    exact ⟨(a, b), hb, rfl⟩
  let A : Finset α := hF.toFinset.image Prod.fst
  let B : Finset β := hF.toFinset.image Prod.snd
  have hmemA : ∀ a ∈ Function.support (fun a => ∑ᶠ b, F (a, b)), a ∈ A := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := hsupp_fst ha
    exact Finset.mem_image.mpr ⟨p, (Set.Finite.mem_toFinset hF).mpr hp, rfl⟩
  have hstep1 : (∑ᶠ a, ∑ᶠ b, F (a, b)) =
      ∑ a ∈ hA.toFinset, ∑ᶠ b, F (a, b) :=
    finsum_eq_sum _ hA
  have hstep2 : (∑ a ∈ hA.toFinset, ∑ᶠ b, F (a, b)) =
      ∑ a ∈ A, ∑ᶠ b, F (a, b) := by
    apply Finset.sum_subset
    · intro a ha
      exact hmemA a ((Set.Finite.mem_toFinset hA).mp ha)
    · intro a _ ha
      have ha' : a ∉ Function.support (fun a => ∑ᶠ b, F (a, b)) :=
        fun h => ha ((Set.Finite.mem_toFinset hA).mpr h)
      exact of_not_not (fun hne => ha' (Function.mem_support.mpr hne))
  have hstep3 : ∀ a, (∑ᶠ b, F (a, b)) = ∑ b ∈ B, F (a, b) := by
    intro a
    rw [finsum_eq_sum _ (hB a)]
    apply Finset.sum_subset
    · intro b hb
      have hb' : F (a, b) ≠ 0 :=
        (Function.mem_support.mp ((Set.Finite.mem_toFinset (hB a)).mp hb))
      exact Finset.mem_image.mpr ⟨(a, b), (Set.Finite.mem_toFinset hF).mpr
        (Function.mem_support.mpr hb'), rfl⟩
    · intro b _ hb
      have hb' : b ∉ Function.support (fun b => F (a, b)) :=
        fun h => hb ((Set.Finite.mem_toFinset (hB a)).mpr h)
      exact of_not_not (fun hne => hb' (Function.mem_support.mpr hne))
  have hstep4 : (∑ a ∈ A, ∑ᶠ b, F (a, b)) = ∑ p ∈ A ×ˢ B, F p := by
    rw [Finset.sum_congr rfl (fun a _ => hstep3 a), Finset.sum_product]
  have hstep5 : (∑ p ∈ A ×ˢ B, F p) = ∑ᶠ p, F p := by
    rw [finsum_eq_sum _ hF]
    refine (Finset.sum_subset ?_ ?_).symm
    · intro p hp
      have hp' : F p ≠ 0 :=
        Function.mem_support.mp ((Set.Finite.mem_toFinset hF).mp hp)
      apply Finset.mem_product.mpr
      constructor
      · exact Finset.mem_image.mpr ⟨p, (Set.Finite.mem_toFinset hF).mpr hp', rfl⟩
      · exact Finset.mem_image.mpr ⟨p, (Set.Finite.mem_toFinset hF).mpr hp', rfl⟩
    · intro p _ hp
      have hp' : p ∉ Function.support F :=
        fun h => hp ((Set.Finite.mem_toFinset hF).mpr h)
      exact of_not_not (fun hne => hp' (Function.mem_support.mpr hne))
  rw [hstep1, hstep2, hstep4, hstep5]

/-- The product of two finite `finsum`s is the `finsum` over the product index. -/
@[blueprint "master_fourier_homogeneous_input_finsum_mul"]
theorem finsum_mul_finsum_of_hasFiniteSupport {ι κ R : Type*} [NonUnitalNonAssocSemiring R]
    (f : ι → R) (g : κ → R) (hf : Function.HasFiniteSupport f)
    (hg : Function.HasFiniteSupport g) :
    (∑ᶠ i, f i) * (∑ᶠ j, g j) = ∑ᶠ p : ι × κ, f p.1 * g p.2 := by
  have hsupp : Function.HasFiniteSupport (fun p : ι × κ => f p.1 * g p.2) := by
    have hprod : ((Function.support f) ×ˢ (Function.support g)).Finite := by
      have heq : (Function.support f) ×ˢ (Function.support g) =
          ↑(hf.toFinset ×ˢ hg.toFinset) := by
        ext ⟨i, j⟩
        simp [Set.Finite.mem_toFinset hf, Set.Finite.mem_toFinset hg]
      rw [heq]; exact Finset.finite_toSet _
    apply Set.Finite.subset hprod
    rintro ⟨i, j⟩ hp
    rw [Function.mem_support] at hp
    apply Set.mk_mem_prod
    · rw [Function.mem_support]; intro h0; rw [h0, zero_mul] at hp; exact hp rfl
    · rw [Function.mem_support]; intro h0; rw [h0, mul_zero] at hp; exact hp rfl
  rw [finsum_mul' f _ hf, finsum_congr (fun i => mul_finsum' g (f i) hg)]
  exact finsum_prod_of_hasFiniteSupport (fun p : ι × κ => f p.1 * g p.2) hsupp

end HodgeAtoms
