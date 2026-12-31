module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_kernel

public section
open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms

/-- Compute the moving images using the projections out of the conormal
module. This orientation allows testing by individual normal vectors. -/
theorem bigJFixed_scheme_images {A : Type*} [Category* A] [Abelian A]
    {J B : Type*} [Fintype J] [Zero B] {K U Q : A} (i : K ⟶ U) [Mono i]
    (q : U ⟶ Q) (w : i ≫ q = 0) (hex : (ShortComplex.mk i q w).Exact)
    (V : J → A) (m : ∀ j, V j ⟶ K) (r : ∀ j, K ⟶ V j)
    (hs : ∀ j, m j ≫ r j = 𝟙 _) (ht : ∑ j, r j ≫ m j = 𝟙 K)
    (a : J → B) (ha : Function.Injective a) (hn : ∀ j, a j ≠ 0)
    (P : B → (U ⟶ U)) (hid : ∀ b, P b ≫ P b = P b)
    (hq : ∀ b, b ≠ 0 → P b ≫ q = 0)
    (ho : ∀ j k, j ≠ k → m j ≫ r k = 0)
    (htest : ∀ b, ∃ t : K ⟶ K, i ≫ P b = t ≫ i ∧
      (∀ j, b = a j → t ≫ r j = r j) ∧ (∀ j, b ≠ a j → t ≫ r j = 0)) :
    (∀ j, Nonempty (image (P (a j)) ≅ V j)) ∧
      ∀ b, b ≠ 0 → b ∉ Set.range a → IsZero (image (P b)) := by
  have ext (j : J) (f g : V j ⟶ K) (h : ∀ k, f ≫ r k = g ≫ r k) : f = g := by
    calc
      f = f ≫ ∑ k, r k ≫ m k := by rw [ht, Category.comp_id]
      _ = g ≫ ∑ k, r k ≫ m k := by
        rw [Preadditive.comp_sum, Preadditive.comp_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [← Category.assoc, h, Category.assoc]
      _ = g := by rw [ht, Category.comp_id]
  apply bigJFixed_weight_kernel i q w hex V m r hs ht a ha hn P hid hq
  · intro j
    obtain ⟨t, he, hy, hn'⟩ := htest (a j)
    have h : m j ≫ t = m j := by
      apply ext
      intro k
      rw [Category.assoc]
      by_cases hk : j = k
      · rw [hy k (congrArg a hk)]
      · rw [hn' k (ha.ne hk), comp_zero, ho j k hk]
    rw [he, ← Category.assoc, h]
  · intro j b hb
    obtain ⟨t, he, hy, hn'⟩ := htest b
    have h : m j ≫ t = 0 := by
      apply ext
      intro k
      rw [Category.assoc, zero_comp]
      by_cases hk : b = a k
      · rw [hy k hk, ho j k (fun e => hb (e.symm ▸ hk))]
      · rw [hn' k hk, comp_zero]
    rw [he, ← Category.assoc, h, zero_comp]

end HodgeAtoms
