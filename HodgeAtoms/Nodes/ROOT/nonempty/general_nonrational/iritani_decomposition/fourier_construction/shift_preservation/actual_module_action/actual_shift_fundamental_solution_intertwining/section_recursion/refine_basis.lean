module
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.Data.Fintype.BigOperators

public section
open CategoryTheory
namespace HodgeAtoms
open scoped Classical
variable {C D : Type*} [Category C] [Preadditive C] [Category D] [Preadditive D]
    {J : Type} [Fintype J]

/-- Refine each block by a basis to get matrix entries indexed by dependent pairs. -/
theorem seidelRefineBasis {U E : D} {A : J → D}
    (m : ∀ j, A j ⟶ E) (r : ∀ j, E ⟶ A j)
    (hm : ∀ j, m j ≫ r j = 𝟙 _) (ho : ∀ j k, j ≠ k → m j ≫ r k = 0)
    (hr : ∑ j, r j ≫ m j = 𝟙 _) (n : J → ℕ)
    (u : ∀ j, Fin (n j) → (U ⟶ A j)) (v : ∀ j, Fin (n j) → (A j ⟶ U))
    (hu : ∀ j a, u j a ≫ v j a = 𝟙 _)
    (hv : ∀ j a b, a ≠ b → u j a ≫ v j b = 0)
    (ht : ∀ j, ∑ a, v j a ≫ u j a = 𝟙 _) :
    let i := fun a : Σ j, Fin (n j) => u a.1 a.2 ≫ m a.1
    let p := fun a : Σ j, Fin (n j) => r a.1 ≫ v a.1 a.2
    (∀ a, i a ≫ p a = 𝟙 _) ∧ (∀ a b, a ≠ b → i a ≫ p b = 0) ∧
      (∑ a, p a ≫ i a = 𝟙 _) := by
  dsimp only
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [Category.assoc, ← Category.assoc (m _), hm, Category.id_comp, hu]
  · rintro ⟨j,a⟩ ⟨k,b⟩ h
    dsimp only
    rw [Category.assoc, ← Category.assoc (m _)]
    by_cases e : j = k
    · subst k
      rw [hm, Category.id_comp, hv _ _ _ (fun h' => h (by rw [h']))]
    · rw [ho j k e, Limits.zero_comp, Limits.comp_zero]
  · rw [Fintype.sum_sigma]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hr
    dsimp only
    simp_rw [Category.assoc, ← Category.assoc (v j _), ← Preadditive.comp_sum,
      ← Preadditive.sum_comp, ht, Category.id_comp]

/-- A split complex with the kernel decomposed into blocks gives a decomposition
after application of an additive functor and a change of frame. -/
theorem seidelSplitBlocks (P : C ⥤ D) [P.Additive] {K B Q : C} {E : D}
    {z : K ⟶ B} {q : B ⟶ Q} {hz : z ≫ q = 0}
    (b : (ShortComplex.mk z q hz).Splitting) (e : P.obj B ≅ E)
    {A : J → C} (m : ∀ j, A j ⟶ K) (r : ∀ j, K ⟶ A j)
    (hm : ∀ j, m j ≫ r j = 𝟙 _) (ho : ∀ j k, j ≠ k → m j ≫ r k = 0)
    (hr : ∑ j, r j ≫ m j = 𝟙 _) :
    let W := fun j : Option J => j.elim Q A
    let i : ∀ j, P.obj (W j) ⟶ E
      | none => P.map b.s ≫ e.hom
      | some j => P.map (m j ≫ z) ≫ e.hom
    ∃ p : ∀ j, E ⟶ P.obj (W j), (∀ j, i j ≫ p j = 𝟙 _) ∧
      (∀ j k, j ≠ k → i j ≫ p k = 0) ∧ (∑ j, p j ≫ i j = 𝟙 _) := by
  intro W i
  let p : ∀ j, E ⟶ P.obj (W j)
    | none => e.inv ≫ P.map q
    | some j => e.inv ≫ P.map (b.r ≫ r j)
  have hsg : b.s ≫ q = 𝟙 _ := b.s_g
  have hfr : z ≫ b.r = 𝟙 _ := b.f_r
  have hid : b.r ≫ z + q ≫ b.s = 𝟙 B := b.id
  refine ⟨p, ?_, ?_, ?_⟩
  · rintro (_|j) <;> dsimp [i, p, W, Option.elim] <;>
      rw [Category.assoc, e.hom_inv_id_assoc, ← P.map_comp]
    · rw [hsg, P.map_id]
    · rw [Category.assoc, ← Category.assoc z, hfr, Category.id_comp, hm, P.map_id]
  · rintro (_|j) (_|k) h
    · exact (h rfl).elim
    all_goals dsimp [i,p,W,Option.elim]; rw [Category.assoc, e.hom_inv_id_assoc, ← P.map_comp]
    · rw [← Category.assoc, b.s_r, Limits.zero_comp, P.map_zero]; rfl
    · rw [Category.assoc, hz, Limits.comp_zero, P.map_zero]; rfl
    · rw [Category.assoc, ← Category.assoc z, hfr, Category.id_comp,
        ho j k (by simpa using h), P.map_zero]; rfl
  · have ht : (∑ j, (b.r ≫ r j) ≫ m j ≫ z) = b.r ≫ z := by
      simp_rw [Category.assoc, ← Category.assoc (r _), ← Preadditive.comp_sum,
        ← Preadditive.sum_comp, hr, Category.id_comp]
    rw [Fintype.sum_option]
    dsimp [i,p,W,Option.elim]
    simp only [Category.assoc, ← Preadditive.comp_sum]
    simp_rw [← Category.assoc (P.map _), ← P.map_comp, ← Preadditive.sum_comp,
      ← P.map_sum, ht, ← Preadditive.comp_add, ← Preadditive.add_comp,
      ← P.map_add, add_comm (q ≫ b.s), hid, P.map_id, Category.id_comp, e.inv_hom_id]

end HodgeAtoms
