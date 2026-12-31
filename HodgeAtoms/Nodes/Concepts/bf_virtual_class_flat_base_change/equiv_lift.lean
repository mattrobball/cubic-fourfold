module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

public section

open CategoryTheory
open DerivedCategory (Q)

namespace HodgeAtoms.Stack

/-- Lift a derived arrow through a full derived functor. A cochain representative
after a further pullback gives one for the original arrow after that pullback. -/
theorem exists_chainMap_via_equivalence
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B]
    {E : CochainComplex A ℤ ⥤ CochainComplex B ℤ}
    {LE : DerivedCategory A ⥤ DerivedCategory B} [LE.Full]
    (a : Q ⋙ LE ≅ E ⋙ Q)
    {K L : CochainComplex A ℤ} {P T : CochainComplex B ℤ}
    (i : E.obj K ≅ P) (j : E.obj L ≅ T) (χ : Q.obj P ⟶ Q.obj T) :
    ∃ ξ : Q.obj K ⟶ Q.obj L,
      ∀ {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
        {G : CochainComplex B ℤ ⥤ CochainComplex C ℤ}
        {LG : DerivedCategory B ⥤ DerivedCategory C}
        (b : Q ⋙ LG ⟶ G ⋙ Q)
        (u : G.obj (E.obj K) ⟶ G.obj (E.obj L)),
        LG.map (LE.map ξ) ≫ LG.map (a.hom.app L) ≫ b.app (E.obj L) =
          (LG.map (a.hom.app K) ≫ b.app (E.obj K)) ≫ Q.map u →
        ∃ v : G.obj P ⟶ G.obj T, LG.map χ ≫ b.app T = b.app P ≫ Q.map v := by
  let s : LE.obj (Q.obj K) ≅ Q.obj P := a.app K ≪≫ Q.mapIso i
  let t : LE.obj (Q.obj L) ≅ Q.obj T := a.app L ≪≫ Q.mapIso j
  let ξ := LE.preimage (s.hom ≫ χ ≫ t.inv)
  have h : LE.map ξ ≫ a.hom.app L ≫ Q.map j.hom =
      (a.hom.app K ≫ Q.map i.hom) ≫ χ := by
    change LE.map ξ ≫ t.hom = s.hom ≫ χ
    simp [ξ]
  refine ⟨ξ, ?_⟩
  intro C _ _ _ G LG b u hu
  refine ⟨G.map i.inv ≫ u ≫ G.map j.hom, ?_⟩
  have ni := b.naturality i.hom
  have nj := b.naturality j.hom
  dsimp only [Functor.comp_map] at ni nj
  apply (cancel_epi (LG.map (a.hom.app K ≫ Q.map i.hom))).mp
  rw [← Category.assoc, ← LG.map_comp, ← h, Functor.map_comp, Functor.map_comp,
    Category.assoc, Category.assoc, nj, ← Category.assoc (LG.map (a.hom.app L)),
    ← Category.assoc, hu]
  rw [Functor.map_comp, Category.assoc (LG.map (a.hom.app K)) (LG.map (Q.map i.hom)),
    ← Category.assoc (LG.map (Q.map i.hom)), ni]
  simp only [Category.assoc, Functor.map_comp]
  rw [← Functor.map_comp_assoc, ← G.map_comp, i.hom_inv_id, G.map_id, CategoryTheory.Functor.map_id, Category.id_comp]

end HodgeAtoms.Stack
