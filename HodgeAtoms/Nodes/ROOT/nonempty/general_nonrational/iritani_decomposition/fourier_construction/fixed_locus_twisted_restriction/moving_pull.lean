module

public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Retract

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms.Stack

/-- The cone of the moving parts commutes with pullback. Let `R` be the composite of `H` with a
triangulated functor `J`, and let a map between `H.obj N` and `H.obj V` be split along two
retracts, with a cone `K` of the map on the complements. If a cone of the map on the complements
of the pulled back retracts, for every splitting along them, is given on one object `K'`, then
`J.obj K` is isomorphic to `K'`. -/
theorem bigJFixed_moving_pull {M C D : Type*} [Category* M] [Category* C] [Category* D]
    [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C]
    [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated D]
    (H : M ⥤ C) (J : C ⥤ D) (R : M ⥤ D) [J.CommShift ℤ] [J.IsTriangulated] (cmp : H ⋙ J ≅ R)
    {N V : M} (a : N ⟶ V) {X₁ X₂ N₁ N₂ K : C}
    (P₁ : Retract X₁ (H.obj N)) (P₂ : Retract X₂ (H.obj V))
    (k₁ : X₁ ⊞ N₁ ≅ H.obj N) (h₁ : biprod.inl ≫ k₁.hom = P₁.i) (h₁' : k₁.inv ≫ biprod.fst = P₁.r)
    (k₂ : X₂ ⊞ N₂ ≅ H.obj V) (h₂ : biprod.inl ≫ k₂.hom = P₂.i) (h₂' : k₂.inv ≫ biprod.fst = P₂.r)
    {β : N₂ ⟶ K} {γ : K ⟶ N₁⟦(1 : ℤ)⟧}
    (tri : Triangle.mk ((biprod.inr ≫ k₁.hom) ≫ H.map a ≫ k₂.inv ≫ biprod.snd) β γ ∈ distTriang C)
    {K' : D}
    (test : ∀ {N₁' N₂' : D} (l₁ : J.obj X₁ ⊞ N₁' ≅ R.obj N) (l₂ : J.obj X₂ ⊞ N₂' ≅ R.obj V),
      biprod.inl ≫ l₁.hom = ((P₁.map J).trans (cmp.app N).retract).i →
      l₁.inv ≫ biprod.fst = ((P₁.map J).trans (cmp.app N).retract).r →
      biprod.inl ≫ l₂.hom = ((P₂.map J).trans (cmp.app V).retract).i →
      l₂.inv ≫ biprod.fst = ((P₂.map J).trans (cmp.app V).retract).r →
      ∃ (β' : N₂' ⟶ K') (γ' : K' ⟶ N₁'⟦(1 : ℤ)⟧),
        Triangle.mk ((biprod.inr ≫ l₁.hom) ≫ R.map a ≫ l₂.inv ≫ biprod.snd) β' γ' ∈ distTriang D) :
    Nonempty (J.obj K ≅ K') := by
  have : PreservesBinaryBiproducts J := preservesBinaryBiproducts_of_preservesBiproducts J
  let l₁ := (J.mapBiprod X₁ N₁).symm ≪≫ J.mapIso k₁ ≪≫ cmp.app N
  let l₂ := (J.mapBiprod X₂ N₂).symm ≪≫ J.mapIso k₂ ≪≫ cmp.app V
  obtain ⟨β',γ',tri'⟩ := test l₁ l₂
    (by
      change biprod.inl ≫ (J.mapBiprod X₁ N₁).inv ≫ J.map k₁.hom ≫ cmp.hom.app N = J.map P₁.i ≫ cmp.hom.app N
      rw [← h₁,Functor.map_comp]
      simp)
    (by
      change ((cmp.inv.app N ≫ J.map k₁.inv) ≫ (J.mapBiprod X₁ N₁).hom) ≫ biprod.fst = cmp.inv.app N ≫ J.map P₁.r
      rw [← h₁',Functor.map_comp]
      simp)
    (by
      change biprod.inl ≫ (J.mapBiprod X₂ N₂).inv ≫ J.map k₂.hom ≫ cmp.hom.app V = J.map P₂.i ≫ cmp.hom.app V
      rw [← h₂,Functor.map_comp]
      simp)
    (by
      change ((cmp.inv.app V ≫ J.map k₂.inv) ≫ (J.mapBiprod X₂ N₂).hom) ≫ biprod.fst = cmp.inv.app V ≫ J.map P₂.r
      rw [← h₂',Functor.map_comp]
      simp)
  have eq : (biprod.inr ≫ l₁.hom) ≫ R.map a ≫ l₂.inv ≫ biprod.snd =
      J.map ((biprod.inr ≫ k₁.hom) ≫ H.map a ≫ k₂.inv ≫ biprod.snd) := by
    change (biprod.inr ≫ (J.mapBiprod X₁ N₁).inv ≫ J.map k₁.hom ≫ cmp.hom.app N) ≫ R.map a ≫
      ((cmp.inv.app V ≫ J.map k₂.inv) ≫ (J.mapBiprod X₂ N₂).hom) ≫ biprod.snd = _
    have nat : cmp.hom.app N ≫ R.map a ≫ cmp.inv.app V = J.map (H.map a) := by
      rw [← cmp.hom.naturality_assoc,Iso.hom_inv_id_app]
      exact Category.comp_id _
    simp only [Category.assoc,Functor.map_comp]
    rw [reassoc_of% nat]
    simp
  rw [eq] at tri'
  have T := J.map_distinguished _ tri
  exact ⟨Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _ T tri' (Iso.refl _) (Iso.refl _)
    ((Category.comp_id _).trans (Category.id_comp _).symm))⟩

end HodgeAtoms.Stack
