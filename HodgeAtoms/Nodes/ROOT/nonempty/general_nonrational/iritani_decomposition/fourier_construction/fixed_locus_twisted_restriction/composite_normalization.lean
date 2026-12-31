module

public import Mathlib.CategoryTheory.Triangulated.Triangulated

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms.Stack

/-- One induction step for a sequence of normalizations. The surviving
evaluation specifies the second projection, even when the splitting of
the octahedral triangle is not unique. -/
theorem bigJFixed_composite_normalization
    {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
    {A B C N P : D} {a : A ⟶ B} {b : B ⟶ N} {u : N ⟶ A⟦(1 : ℤ)⟧}
    {c : B ⟶ C} {d : C ⟶ P} {v : P ⟶ B⟦(1 : ℤ)⟧}
    (h : Triangle.mk a b u ∈ distTriang D) (k : Triangle.mk c d v ∈ distTriang D)
    (e : C ⟶ N) (he : c ≫ e = b) :
    ∃ δ : P ⊞ N ⟶ A⟦(1 : ℤ)⟧, Triangle.mk (a ≫ c) (biprod.lift d e) δ ∈ distTriang D := by
  obtain ⟨T, f, g, ht⟩ := distinguished_cocone_triangle (a ≫ c)
  let o := Triangulated.someOctahedron (show a ≫ c = a ≫ c from rfl) h k ht
  have hz : v ≫ b⟦(1 : ℤ)⟧' = 0 := by
    rw [← he, Functor.map_comp, ← Category.assoc,
      show v ≫ c⟦(1 : ℤ)⟧' = 0 from comp_distTriang_mor_zero₃₁ _ k, zero_comp]
  obtain ⟨i, hi, hj⟩ := exists_iso_binaryBiproduct_of_distTriang _ o.mem hz
  change T ≅ N ⊞ P at i
  change o.m₁ ≫ i.hom = biprod.inl at hi
  change o.m₃ = i.hom ≫ biprod.snd at hj
  let r := i.hom ≫ biprod.fst
  have hr : o.m₁ ≫ r = 𝟙 N := by unfold r; rw [← Category.assoc, hi, biprod.inl_fst]
  have hdiff : c ≫ (e - f ≫ r) = 0 := by
    rw [Preadditive.comp_sub, he, ← Category.assoc, ← o.comm₁, Category.assoc, hr,
      Category.comp_id, sub_self]
  obtain ⟨t, ht'⟩ := Triangle.yoneda_exact₂ _ k (e - f ≫ r) hdiff
  change P ⟶ N at t
  change e - f ≫ r = d ≫ t at ht'
  let j : N ⊞ P ≅ P ⊞ N :=
    { hom := biprod.lift biprod.snd (biprod.fst + biprod.snd ≫ t)
      inv := biprod.lift (biprod.snd - biprod.fst ≫ t) biprod.fst
      hom_inv_id := by ext <;> simp [Preadditive.comp_sub]
      inv_hom_id := by ext <;> simp [Preadditive.comp_add] }
  let l := i ≪≫ j
  have hl : f ≫ l.hom = biprod.lift d e := by
    have hd : f ≫ i.hom ≫ biprod.snd = d := hj ▸ o.comm₃
    apply biprod.hom_ext
    · simpa [l,j] using hd
    · simp only [l, Iso.trans_hom, j, Category.assoc, biprod.lift_snd, Preadditive.comp_add]
      rw [← Category.assoc i.hom, ← Category.assoc f _ t, hd, ← ht']
      exact add_sub_cancel _ _
  refine ⟨l.inv ≫ g, isomorphic_distinguished _ ht _ ?_⟩
  refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) l.symm ?_ ?_ ?_
  · simp
  · simp [← hl]
  · simp

end HodgeAtoms.Stack
