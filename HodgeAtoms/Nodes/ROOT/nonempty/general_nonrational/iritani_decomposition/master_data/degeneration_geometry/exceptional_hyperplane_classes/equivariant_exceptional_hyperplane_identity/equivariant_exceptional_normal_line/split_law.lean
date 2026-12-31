module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

public section

open CategoryTheory

namespace HodgeAtoms

variable {C D E : Type*} [Category C] [Category D] [Category E]

/-- The componentwise sum restricts to the first summand along the inclusion. -/
theorem map_inl_comp_split_sum [Preadditive C] [Preadditive D] (A Q : C ⥤ D) [A.Additive]
    {W N O : C} {jN : N ⟶ W} {jO : O ⟶ W} {pN : W ⟶ N} {pO : W ⟶ O}
    (h1 : jN ≫ pN = 𝟙 N) (h2 : jN ≫ pO = 0)
    (φN : A.obj N ⟶ Q.obj N) (φO : A.obj O ⟶ Q.obj O) :
    A.map jN ≫ (A.map pN ≫ φN ≫ Q.map jN + A.map pO ≫ φO ≫ Q.map jO) =
      φN ≫ Q.map jN := by
  rw [Preadditive.comp_add, ← A.map_comp_assoc, ← A.map_comp_assoc, h1, h2, A.map_id,
    A.map_zero, Limits.zero_comp, add_zero, Category.id_comp]

/-- The componentwise sum restricts to the second summand along the inclusion. -/
theorem map_inr_comp_split_sum [Preadditive C] [Preadditive D] (A Q : C ⥤ D) [A.Additive]
    {W N O : C} {jN : N ⟶ W} {jO : O ⟶ W} {pN : W ⟶ N} {pO : W ⟶ O}
    (h1 : jO ≫ pO = 𝟙 O) (h2 : jO ≫ pN = 0)
    (φN : A.obj N ⟶ Q.obj N) (φO : A.obj O ⟶ Q.obj O) :
    A.map jO ≫ (A.map pN ≫ φN ≫ Q.map jN + A.map pO ≫ φO ≫ Q.map jO) =
      φO ≫ Q.map jO := by
  rw [Preadditive.comp_add, ← A.map_comp_assoc, ← A.map_comp_assoc, h1, h2, A.map_id,
    A.map_zero, Limits.zero_comp, zero_add, Category.id_comp]

/-- Two morphisms out of `K.obj W` agree when they agree on both summands. -/
theorem hom_ext_of_split [Preadditive C] [Preadditive E] (K : C ⥤ E) [K.Additive]
    {W N O : C} {jN : N ⟶ W} {jO : O ⟶ W} {pN : W ⟶ N} {pO : W ⟶ O}
    (htot : pN ≫ jN + pO ≫ jO = 𝟙 W) {Y : E} {f g : K.obj W ⟶ Y}
    (hN : K.map jN ≫ f = K.map jN ≫ g) (hO : K.map jO ≫ f = K.map jO ≫ g) : f = g := by
  have key : ∀ k : K.obj W ⟶ Y,
      k = K.map pN ≫ K.map jN ≫ k + K.map pO ≫ K.map jO ≫ k := fun k => by
    rw [← K.map_comp_assoc, ← K.map_comp_assoc, ← Preadditive.add_comp, ← K.map_add, htot,
      K.map_id, Category.id_comp]
  rw [key f, key g, hN, hO]

/-- The unit law passes along a morphism intertwining two comparison maps. -/
theorem unit_side_naturality {A Q : C ⥤ D} {U : D ⥤ E} {K L : C ⥤ E}
    (α : K ⟶ A ⋙ U) (β : Q ⋙ U ⟶ L) {W N : C} (j : N ⟶ W)
    {φ : A.obj N ⟶ Q.obj N} {Φ : A.obj W ⟶ Q.obj W} (h : A.map j ≫ Φ = φ ≫ Q.map j) :
    K.map j ≫ α.app W ≫ U.map Φ ≫ β.app W =
      (α.app N ≫ U.map φ ≫ β.app N) ≫ L.map j := by
  have hα := α.naturality j
  have hβ := β.naturality j
  simp only [Functor.comp_map] at hα hβ
  rw [reassoc_of% hα, ← U.map_comp_assoc, h, U.map_comp_assoc, hβ, Category.assoc,
    Category.assoc]

/-- The two-step side of the cocycle law passes along an intertwining morphism. -/
theorem cocycle_side_naturality {A Q : C ⥤ D} {B R : D ⥤ E} {K L : C ⥤ E}
    (γ' : K ⟶ A ⋙ B) (δ : Q ⋙ B ⟶ A ⋙ R) (ε : Q ⋙ R ⟶ L) {W N : C} (j : N ⟶ W)
    {φ : A.obj N ⟶ Q.obj N} {Φ : A.obj W ⟶ Q.obj W} (h : A.map j ≫ Φ = φ ≫ Q.map j) :
    K.map j ≫ γ'.app W ≫ B.map Φ ≫ δ.app W ≫ R.map Φ ≫ ε.app W =
      (γ'.app N ≫ B.map φ ≫ δ.app N ≫ R.map φ ≫ ε.app N) ≫ L.map j := by
  have hγ := γ'.naturality j
  have hδ := δ.naturality j
  have hε := ε.naturality j
  simp only [Functor.comp_map] at hγ hδ hε
  rw [reassoc_of% hγ, ← B.map_comp_assoc, h, B.map_comp_assoc, reassoc_of% hδ,
    ← R.map_comp_assoc, h, R.map_comp_assoc, hε]
  simp only [Category.assoc]

/-- The cocycle law for a componentwise sum follows from the two summand laws. -/
theorem cocycle_law_of_split [Preadditive C] [Preadditive E] {A Q : C ⥤ D}
    {M B R : D ⥤ E} {K L : C ⥤ E} [K.Additive]
    (α : K ⟶ A ⋙ M) (β : Q ⋙ M ⟶ L) (γ' : K ⟶ A ⋙ B) (δ : Q ⋙ B ⟶ A ⋙ R) (ε : Q ⋙ R ⟶ L)
    {W N O : C} {jN : N ⟶ W} {jO : O ⟶ W} {pN : W ⟶ N} {pO : W ⟶ O}
    (htot : pN ≫ jN + pO ≫ jO = 𝟙 W)
    {φN : A.obj N ⟶ Q.obj N} {φO : A.obj O ⟶ Q.obj O} {Φ : A.obj W ⟶ Q.obj W}
    (hN : A.map jN ≫ Φ = φN ≫ Q.map jN) (hO : A.map jO ≫ Φ = φO ≫ Q.map jO)
    (lawN : α.app N ≫ M.map φN ≫ β.app N =
      γ'.app N ≫ B.map φN ≫ δ.app N ≫ R.map φN ≫ ε.app N)
    (lawO : α.app O ≫ M.map φO ≫ β.app O =
      γ'.app O ≫ B.map φO ≫ δ.app O ≫ R.map φO ≫ ε.app O) :
    α.app W ≫ M.map Φ ≫ β.app W =
      γ'.app W ≫ B.map Φ ≫ δ.app W ≫ R.map Φ ≫ ε.app W := by
  refine hom_ext_of_split K htot ?_ ?_
  · rw [unit_side_naturality α β jN hN, cocycle_side_naturality γ' δ ε jN hN, lawN]
  · rw [unit_side_naturality α β jO hO, cocycle_side_naturality γ' δ ε jO hO, lawO]

/-- The unit law for a componentwise sum follows from the two summand laws. -/
theorem unit_law_of_split [Preadditive C] [Preadditive E] {A Q : C ⥤ D}
    {U : D ⥤ E} {K : C ⥤ E} [K.Additive] (α : K ⟶ A ⋙ U) (β : Q ⋙ U ⟶ K)
    {W N O : C} {jN : N ⟶ W} {jO : O ⟶ W} {pN : W ⟶ N} {pO : W ⟶ O}
    (htot : pN ≫ jN + pO ≫ jO = 𝟙 W)
    {φN : A.obj N ⟶ Q.obj N} {φO : A.obj O ⟶ Q.obj O} {Φ : A.obj W ⟶ Q.obj W}
    (hN : A.map jN ≫ Φ = φN ≫ Q.map jN) (hO : A.map jO ≫ Φ = φO ≫ Q.map jO)
    (lawN : α.app N ≫ U.map φN ≫ β.app N = 𝟙 _)
    (lawO : α.app O ≫ U.map φO ≫ β.app O = 𝟙 _) :
    α.app W ≫ U.map Φ ≫ β.app W = 𝟙 _ := by
  refine hom_ext_of_split K htot ?_ ?_
  · rw [unit_side_naturality α β jN hN, lawN, Category.id_comp, Category.comp_id]
  · rw [unit_side_naturality α β jO hO, lawO, Category.id_comp, Category.comp_id]


/-- The cocycle law for a componentwise sum, in decomposed bridge form: the
bridges `β`, `γ'`, `δ` of `cocycle_law_of_split` are given as composites
`β1 ≫ β2`, `γ1 ≫ γ2`, `δ1 ≫ δ2 ≫ δ3`, and both hypotheses and conclusion are
spelled with the individual bridge components. -/
theorem cocycle_law_of_split_decomposed [Preadditive C] [Preadditive E] {A Q : C ⥤ D}
    {M B R : D ⥤ E} {K L L1 L2 L3 L4 : C ⥤ E} [K.Additive]
    (α : K ⟶ A ⋙ M) (β1 : Q ⋙ M ⟶ L1) (β2 : L1 ⟶ L)
    (γ1 : K ⟶ L2) (γ2 : L2 ⟶ A ⋙ B) (δ1 : Q ⋙ B ⟶ L3) (δ2 : L3 ⟶ L4)
    (δ3 : L4 ⟶ A ⋙ R) (ε : Q ⋙ R ⟶ L)
    {W N O : C} {jN : N ⟶ W} {jO : O ⟶ W} {pN : W ⟶ N} {pO : W ⟶ O}
    (htot : pN ≫ jN + pO ≫ jO = 𝟙 W)
    {φN : A.obj N ⟶ Q.obj N} {φO : A.obj O ⟶ Q.obj O} {Φ : A.obj W ⟶ Q.obj W}
    (hN : A.map jN ≫ Φ = φN ≫ Q.map jN) (hO : A.map jO ≫ Φ = φO ≫ Q.map jO)
    (lawN : α.app N ≫ M.map φN ≫ β1.app N ≫ β2.app N =
      γ1.app N ≫ γ2.app N ≫ B.map φN ≫ δ1.app N ≫ δ2.app N ≫ δ3.app N ≫
        R.map φN ≫ ε.app N)
    (lawO : α.app O ≫ M.map φO ≫ β1.app O ≫ β2.app O =
      γ1.app O ≫ γ2.app O ≫ B.map φO ≫ δ1.app O ≫ δ2.app O ≫ δ3.app O ≫
        R.map φO ≫ ε.app O) :
    α.app W ≫ M.map Φ ≫ β1.app W ≫ β2.app W =
      γ1.app W ≫ γ2.app W ≫ B.map Φ ≫ δ1.app W ≫ δ2.app W ≫ δ3.app W ≫
        R.map Φ ≫ ε.app W := by
  have lawN' : α.app N ≫ M.map φN ≫ (β1 ≫ β2).app N =
      (γ1 ≫ γ2).app N ≫ B.map φN ≫ (δ1 ≫ δ2 ≫ δ3).app N ≫ R.map φN ≫ ε.app N := by
    simpa only [NatTrans.comp_app, Category.assoc] using lawN
  have lawO' : α.app O ≫ M.map φO ≫ (β1 ≫ β2).app O =
      (γ1 ≫ γ2).app O ≫ B.map φO ≫ (δ1 ≫ δ2 ≫ δ3).app O ≫ R.map φO ≫ ε.app O := by
    simpa only [NatTrans.comp_app, Category.assoc] using lawO
  simpa only [NatTrans.comp_app, Category.assoc] using
    cocycle_law_of_split α (β1 ≫ β2) (γ1 ≫ γ2) (δ1 ≫ δ2 ≫ δ3) ε htot hN hO lawN' lawO'

end HodgeAtoms
