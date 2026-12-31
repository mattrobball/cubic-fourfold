module

public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.CategoryTheory.Retract

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C]

/-- For a separating torus element, its difference from the identity becomes
invertible after adding the fixed projector. Equivariance for this one element
therefore implies compatibility with the projectors. -/
theorem bigJFixed_projector_compatibility {A B X Y : C}
    (P : Retract X A) (L : Retract Y B) (d : A ⟶ A) (e : B ⟶ B)
    (hi : P.i ≫ d = 0) (hp : d ≫ P.r = 0) (hl : L.i ≫ e = 0) (hr : e ≫ L.r = 0)
    (hd : IsIso (d + P.r ≫ P.i)) (he : IsIso (e + L.r ≫ L.i))
    (f : A ⟶ B) (hf : d ≫ f = f ≫ e) :
    f ≫ L.r ≫ L.i = P.r ≫ P.i ≫ f := by
  have h₁ : f ≫ L.r = P.r ≫ P.i ≫ f ≫ L.r := by
    apply (cancel_epi (d + P.r ≫ P.i)).mp
    simp only [Preadditive.add_comp, Category.assoc, reassoc_of% hf, hr, comp_zero, zero_add,
      reassoc_of% P.retract, reassoc_of% hp, zero_comp]
  have h₂ : P.i ≫ f = P.i ≫ f ≫ L.r ≫ L.i := by
    apply (cancel_mono (e + L.r ≫ L.i)).mp
    simp only [Preadditive.comp_add, Category.assoc, ← hf, reassoc_of% L.retract,
      hl, comp_zero, zero_add, reassoc_of% hi, zero_comp]
  rw [← Category.assoc, h₁, Category.assoc, Category.assoc, Category.assoc, ← h₂]

variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

/-- Lift the fixed normalized source cotangent through a distinguished
triangle with moving conormal term. The projection is normalization followed
by projection to the fixed part. -/
theorem bigJFixed_invariant_source {A B D X : C} {a : A ⟶ B} {b : B ⟶ D}
    {δ : D ⟶ A⟦(1 : ℤ)⟧} (ht : Triangle.mk a b δ ∈ distTriang C)
    (P : Retract X D) (s : A ⟶ A) (d : B ⟶ B) (e : D ⟶ D)
    (ha : s ≫ a = a ≫ d) (hb : d ≫ b = b ≫ e) (hc : e ≫ δ = δ ≫ s⟦(1 : ℤ)⟧')
    (hs : IsIso s) (hi : P.i ≫ e = 0) (hr : e ≫ P.r = 0)
    (he : IsIso (e + P.r ≫ P.i)) :
    ∃ N : Retract X B, N.r = b ≫ P.r ∧ N.i ≫ b = P.i ∧ N.i ≫ d = 0 ∧
      d ≫ N.r = 0 ∧ IsIso (d + N.r ≫ N.i) := by
  have hz : P.i ≫ δ = 0 := by
    apply (cancel_mono (s⟦(1 : ℤ)⟧')).mp
    rw [Category.assoc, ← hc, ← Category.assoc, hi, zero_comp, zero_comp]
  obtain ⟨j, hj⟩ := Triangle.coyoneda_exact₃ _ ht P.i hz
  change P.i = j ≫ b at hj
  have hjd : (j ≫ d) ≫ b = 0 := by
    rw [Category.assoc, hb, ← Category.assoc, ← hj, hi]
  obtain ⟨k, hk⟩ := Triangle.coyoneda_exact₂ _ ht (j ≫ d) hjd
  change j ≫ d = k ≫ a at hk
  have hab : a ≫ b = 0 := comp_distTriang_mor_zero₁₂ _ ht
  let i := (show X ⟶ B from j) - k ≫ inv s ≫ a
  have hib : i ≫ b = P.i := by
    simp only [i, Preadditive.sub_comp, Category.assoc, hab, comp_zero, sub_zero, hj]
  have hid : i ≫ d = 0 := by
    simp only [i, Preadditive.sub_comp, Category.assoc, ← ha, IsIso.inv_hom_id_assoc, hk, sub_self]
  let N : Retract X B := ⟨i, b ≫ P.r, by rw [← Category.assoc, hib, P.retract]⟩
  refine ⟨N, rfl, hib, hid, ?_, ?_⟩
  · change d ≫ b ≫ P.r = 0
    rw [← Category.assoc, hb, Category.assoc, hr, comp_zero]
  · let φ : Triangle.mk a b δ ⟶ Triangle.mk a b δ :=
      { hom₁ := s
        hom₂ := d + N.r ≫ N.i
        hom₃ := e + P.r ≫ P.i
        comm₁ := by
          change a ≫ (d + (b ≫ P.r) ≫ i) = s ≫ a
          rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, hab, zero_comp,
            zero_comp, add_zero, ha]
        comm₂ := by
          change b ≫ (e + P.r ≫ P.i) = (d + (b ≫ P.r) ≫ i) ≫ b
          rw [Preadditive.comp_add, Preadditive.add_comp, hb, Category.assoc, hib, Category.assoc]
        comm₃ := by
          change δ ≫ s⟦(1 : ℤ)⟧' = (e + P.r ≫ P.i) ≫ δ
          rw [Preadditive.add_comp, hc, Category.assoc, hz, comp_zero, add_zero] }
    exact isIso₂_of_isIso₁₃ φ ht ht hs he

end HodgeAtoms.Stack
