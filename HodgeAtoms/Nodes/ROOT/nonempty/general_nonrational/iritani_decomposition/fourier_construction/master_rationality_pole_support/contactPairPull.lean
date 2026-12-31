module

public import TauCeti.CategoryTheory.Monoidal.NaturalTransformation

public noncomputable section

open CategoryTheory MonoidalCategory Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped MonoidalCategory

namespace HodgeAtoms

universe u v u' v' u'' v''
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
  {E : Type u''} [Category.{v''} E] [MonoidalCategory E]
  {A B A' B' : C}

def contactPairPull (F : C ⥤ D) [F.Monoidal] (e : 𝟙_ C ≅ A ⊗ B) :
    𝟙_ D ≅ F.obj A ⊗ F.obj B :=
  εIso F ≪≫ F.mapIso e ≪≫ (μIso F A B).symm

theorem contactPairPull_natural {F G : C ⥤ D} [F.Monoidal] [G.Monoidal]
    (c : F ⟶ G) [c.IsMonoidal] (e : 𝟙_ C ≅ A ⊗ B) :
    (contactPairPull F e).hom ≫ (c.app A ⊗ₘ c.app B) = (contactPairPull G e).hom := by
  simp only [contactPairPull, Iso.trans_hom, εIso_hom, Functor.mapIso_hom, Iso.symm_hom,
    μIso_inv, Category.assoc]
  rw [NatTrans.IsMonoidal.δ_comp_tensorHom_app, c.naturality_assoc,
    NatTrans.IsMonoidal.unit_assoc]

theorem contactPairPull_map (F : C ⥤ D) [F.Monoidal] (e : 𝟙_ C ≅ A ⊗ B)
    (i : A ⟶ A') (j : B ⟶ B') :
    (contactPairPull F e).hom ≫ (F.map i ⊗ₘ F.map j) =
      ε F ≫ F.map (e.hom ≫ (i ⊗ₘ j)) ≫ δ F A' B' := by
  simp only [contactPairPull, Iso.trans_hom, εIso_hom, Functor.mapIso_hom, Iso.symm_hom,
    μIso_inv, Category.assoc, Functor.map_comp, δ_natural]

theorem contactPairPull_comp (F : C ⥤ D) [F.Monoidal] (G : D ⥤ E) [G.Monoidal]
    (e : 𝟙_ C ≅ A ⊗ B) :
    contactPairPull (F ⋙ G) e = contactPairPull G (contactPairPull F e) := by
  ext1
  simp only [contactPairPull, Iso.trans_hom, εIso_hom, Functor.mapIso_hom, Iso.symm_hom,
    μIso_inv, comp_δ, comp_ε, Functor.comp_map, Functor.map_comp, Category.assoc]

end HodgeAtoms
