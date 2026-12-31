module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract.api
public import Mathlib.Data.Fintype.BigOperators
public section
open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms.Stack



/-- Spectral summands of a finite diagonal action with distinct scalar values. -/
theorem bigJFixed_spectral_diagonal {C : Type*} [Category* C] [Preadditive C]
    {J B : Type*} [Fintype J] {K : C} (V : J → C)
    (r : ∀ j, K ⟶ V j) (m : ∀ j, V j ⟶ K)
    (hs : ∀ j, m j ≫ r j = 𝟙 _) (ht : ∑ j, r j ≫ m j = 𝟙 K)
    (ho : ∀ j k, j ≠ k → m j ≫ r k = 0)
    (a : J → B) (ha : Function.Injective a)
    (s : B → ∀ X : C, X ⟶ X)
    (nat : ∀ b {X Y : C} (f : X ⟶ Y), s b X ≫ f = f ≫ s b Y)
    (hd : ∀ b c, b ≠ c → ∀ X, IsIso (s b X - s c X))
    (T : K ⟶ K) (hr : ∀ j, T ≫ r j = r j ≫ s (a j) (V j)) :
    (∀ j, ∃ P : Retract (V j) K, bigJFixed_spectral_retract (T - s (a j) K) P) ∧
    (∀ b, b ∉ Set.range a → IsIso (T - s b K)) := by
  have ext {X : C} (f g : X ⟶ K) (h : ∀ j, f ≫ r j = g ≫ r j) : f = g := by
    calc f = f ≫ ∑ j, r j ≫ m j := by rw [ht,Category.comp_id]
         _ = g ≫ ∑ j, r j ≫ m j := by
           simp only [Preadditive.comp_sum,← Category.assoc,h]
         _ = g := by rw [ht,Category.comp_id]
  have iso (D : K ⟶ K) (h : ∀ j, ∃ u : V j ⟶ V j, IsIso u ∧ D ≫ r j = r j ≫ u) :
      IsIso D := by
    choose u hu he using h
    let R := ∑ j, r j ≫ inv (u j) ≫ m j
    have eq (j) : R ≫ r j = r j ≫ inv (u j) := by
      dsimp only [R]
      rw [Preadditive.sum_comp,Finset.sum_eq_single j]
      · simp only [Category.assoc,hs,Category.comp_id]
      · intro k _ hkj
        simp only [Category.assoc,ho k j hkj,comp_zero]
      · simp
    refine ⟨R,ext _ _ (fun j => ?_),ext _ _ (fun j => ?_)⟩
    · rw [Category.assoc,eq,← Category.assoc,he,Category.assoc,IsIso.hom_inv_id,Category.comp_id,Category.id_comp]
    · rw [Category.assoc,he,← Category.assoc,eq,Category.assoc,IsIso.inv_hom_id,Category.comp_id,Category.id_comp]
  have diff (b j) : (T - s b K) ≫ r j = r j ≫ (s (a j) (V j) - s b (V j)) := by
    rw [Preadditive.sub_comp,hr,nat,Preadditive.comp_sub]
  constructor
  · intro j
    refine ⟨⟨m j,r j,hs j⟩,(bigJFixed_spectral_retract_iff ..).mpr ⟨?_,?_,?_⟩⟩
    · change m j ≫ (T - s (a j) K) = 0
      apply ext
      intro k
      rw [Category.assoc,diff,zero_comp]
      by_cases h : j = k
      · subst k
        rw [sub_self,comp_zero,comp_zero]
      rw [← Category.assoc,ho _ _ h,zero_comp]
    · change (T - s (a j) K) ≫ r j = 0
      rw [diff,sub_self,comp_zero]
    · change IsIso (T - s (a j) K + r j ≫ m j)
      apply iso
      intro k
      by_cases h : j = k
      · subst k
        refine ⟨𝟙 _,inferInstance,?_⟩
        rw [Preadditive.add_comp,diff,sub_self,comp_zero,zero_add,Category.assoc,hs]
      refine ⟨_,hd _ _ (ha.ne (Ne.symm h)) (V k),?_⟩
      rw [Preadditive.add_comp,diff,Category.assoc,ho _ _ h,comp_zero,add_zero]
  · intro b hb
    exact iso _ fun j => ⟨_,hd _ _ (fun h => hb ⟨j,h⟩) (V j),diff b j⟩
end HodgeAtoms.Stack
