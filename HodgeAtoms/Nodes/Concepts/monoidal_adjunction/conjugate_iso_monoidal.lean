module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

public section

open CategoryTheory MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal

namespace CategoryTheory.Adjunction

/-- The conjugate of a right-adjoint isomorphism that carries the lax unit map of the
second right adjoint to that of the first carries the lax unit map of the first
left adjoint to that of the second, provided the oplax units of the left adjoints are
the ones induced by the adjunctions. -/
@[blueprint "CategoryTheory.Adjunction.conjugateIso_ε_of_right_ε"]
theorem conjugateIso_ε_of_right_ε
    {A B : Type*} [Category* A] [Category* B] [MonoidalCategory A] [MonoidalCategory B]
    {F F' : A ⥤ B} {G G' : B ⥤ A} (adj : F ⊣ G) (adj' : F' ⊣ G')
    [G.LaxMonoidal] [G'.LaxMonoidal] [F.Monoidal] [F'.Monoidal]
    (hη : Functor.OplaxMonoidal.η F = @Functor.OplaxMonoidal.η _ _ _ _ _ _ F adj.leftAdjointOplaxMonoidal)
    (hη' : Functor.OplaxMonoidal.η F' = @Functor.OplaxMonoidal.η _ _ _ _ _ _ F' adj'.leftAdjointOplaxMonoidal)
    (e : G' ≅ G)
    (he : ε G' ≫ e.hom.app (𝟙_ B) = ε G) :
    ε F ≫ ((conjugateIsoEquiv adj' adj).symm e).hom.app (𝟙_ A) = ε F' := by
  have homEquiv_comp_of_conjugate
      {F F' : A ⥤ B} {G G' : B ⥤ A} (adj : F ⊣ G) (adj' : F' ⊣ G')
      (α : F ⟶ F') (X : A) (Y : B) (h : F'.obj X ⟶ Y) :
      adj.homEquiv X Y (α.app X ≫ h) =
        adj'.homEquiv X Y h ≫ (conjugateEquiv adj' adj α).app Y := by
    rw [conjugateEquiv_apply_app, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
      ← Category.assoc (adj'.unit.app X ≫ G'.map h)]
    erw [adj.unit.naturality (adj'.unit.app X ≫ G'.map h)]
    simp only [Functor.comp_obj, Functor.comp_map, Category.assoc, ← G.map_comp]
    rw [α.naturality_assoc, F'.map_comp_assoc]
    erw [adj'.counit.naturality]
    simp only [Functor.id_obj, Functor.id_map, adj'.left_triangle_components_assoc]
  have hη_eq : ((conjugateIsoEquiv adj' adj).symm e).hom.app (𝟙_ A) ≫ Functor.OplaxMonoidal.η F' =
      Functor.OplaxMonoidal.η F := by
    apply (adj.homEquiv (𝟙_ A) (𝟙_ B)).injective
    rw [homEquiv_comp_of_conjugate adj adj']
    have hconj : conjugateEquiv adj' adj ((conjugateIsoEquiv adj' adj).symm e).hom = e.hom := by
      simp [conjugateIsoEquiv]
    rw [hconj, hη, hη', Adjunction.leftAdjointOplaxMonoidal_η, Adjunction.leftAdjointOplaxMonoidal_η,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply, he]
  have h1 := congrArg (fun u => ε F ≫ u ≫ ε F') hη_eq
  rw [Category.assoc, Functor.Monoidal.η_ε, Category.comp_id, ← Category.assoc,
    Functor.Monoidal.ε_η, Category.id_comp] at h1
  exact h1

/-- The conjugate of a right-adjoint isomorphism that carries the lax tensor map of the
second right adjoint to that of the first carries the lax tensor map of the first
left adjoint to that of the second, provided the oplax tensor maps of the left adjoints
are the ones induced by the adjunctions. -/
@[blueprint "CategoryTheory.Adjunction.conjugateIso_μ_of_right_μ"]
theorem conjugateIso_μ_of_right_μ
    {A B : Type*} [Category* A] [Category* B] [MonoidalCategory A] [MonoidalCategory B]
    {F F' : A ⥤ B} {G G' : B ⥤ A} (adj : F ⊣ G) (adj' : F' ⊣ G')
    [G.LaxMonoidal] [G'.LaxMonoidal] [F.Monoidal] [F'.Monoidal]
    (hδ : ∀ X Y, Functor.OplaxMonoidal.δ F X Y =
      @Functor.OplaxMonoidal.δ _ _ _ _ _ _ F adj.leftAdjointOplaxMonoidal X Y)
    (hδ' : ∀ X Y, Functor.OplaxMonoidal.δ F' X Y =
      @Functor.OplaxMonoidal.δ _ _ _ _ _ _ F' adj'.leftAdjointOplaxMonoidal X Y)
    (e : G' ≅ G)
    (hμ : ∀ X Y, μ G' X Y ≫ e.hom.app (X ⊗ Y) = (e.hom.app X ⊗ₘ e.hom.app Y) ≫ μ G X Y)
    (X Y : A) :
    μ F X Y ≫ ((conjugateIsoEquiv adj' adj).symm e).hom.app (X ⊗ Y) =
      (((conjugateIsoEquiv adj' adj).symm e).hom.app X ⊗ₘ
        ((conjugateIsoEquiv adj' adj).symm e).hom.app Y) ≫ μ F' X Y := by
  have homEquiv_comp_of_conjugate
      {F F' : A ⥤ B} {G G' : B ⥤ A} (adj : F ⊣ G) (adj' : F' ⊣ G')
      (α : F ⟶ F') (X : A) (Y : B) (h : F'.obj X ⟶ Y) :
      adj.homEquiv X Y (α.app X ≫ h) =
        adj'.homEquiv X Y h ≫ (conjugateEquiv adj' adj α).app Y := by
    rw [conjugateEquiv_apply_app, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
      ← Category.assoc (adj'.unit.app X ≫ G'.map h)]
    erw [adj.unit.naturality (adj'.unit.app X ≫ G'.map h)]
    simp only [Functor.comp_obj, Functor.comp_map, Category.assoc, ← G.map_comp]
    rw [α.naturality_assoc, F'.map_comp_assoc]
    erw [adj'.counit.naturality]
    simp only [Functor.id_obj, Functor.id_map, adj'.left_triangle_components_assoc]
  let α : F ⟶ F' := ((conjugateIsoEquiv adj' adj).symm e).hom
  have hconj : conjugateEquiv adj' adj α = e.hom := by
    simp [α]
  have hZ : ∀ Z : A, adj.unit.app Z ≫ G.map (α.app Z) = adj'.unit.app Z ≫ e.hom.app (F'.obj Z) := by
    intro Z
    have h1 := homEquiv_comp_of_conjugate adj adj' α Z (F'.obj Z) (𝟙 (F'.obj Z))
    simp only [Category.comp_id, hconj, Adjunction.homEquiv_unit, Functor.map_id] at h1
    erw [Category.comp_id] at h1
    exact h1
  have hδ_eq : α.app (X ⊗ Y) ≫ Functor.OplaxMonoidal.δ F' X Y =
      Functor.OplaxMonoidal.δ F X Y ≫ (α.app X ⊗ₘ α.app Y) := by
    apply (adj.homEquiv (X ⊗ Y) (F'.obj X ⊗ F'.obj Y)).injective
    rw [homEquiv_comp_of_conjugate adj adj', hconj, adj.homEquiv_naturality_right,
      hδ X Y, hδ' X Y, Adjunction.leftAdjointOplaxMonoidal_δ,
      Adjunction.leftAdjointOplaxMonoidal_δ, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      Category.assoc, hμ (F'.obj X) (F'.obj Y), ← Category.assoc, tensorHom_comp_tensorHom,
      Category.assoc, ← Functor.LaxMonoidal.μ_natural, ← Category.assoc, tensorHom_comp_tensorHom,
      hZ X, hZ Y]
  have h1 := congrArg (fun u => μ F X Y ≫ u ≫ μ F' X Y) hδ_eq
  rw [Category.assoc, Category.assoc, Functor.Monoidal.δ_μ, Category.comp_id,
    ← Category.assoc (μ F X Y), Functor.Monoidal.μ_δ, Category.id_comp] at h1
  exact h1

/-- For a composite adjunction, the oplax unit of the composite left adjoint, from the
composite monoidal structure, agrees with the unit induced by the composite adjunction,
provided each factor's oplax unit agrees with its induced one. -/
@[blueprint "CategoryTheory.Adjunction.comp_leftAdjointOplaxMonoidal_η"]
theorem comp_leftAdjointOplaxMonoidal_η
    {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory C]
    {F : A ⥤ B} {RF : B ⥤ A} (adjF : F ⊣ RF)
    {G : B ⥤ C} {RG : C ⥤ B} (adjG : G ⊣ RG)
    [RF.LaxMonoidal] [RG.LaxMonoidal] [F.Monoidal] [G.Monoidal]
    (hηF : Functor.OplaxMonoidal.η F =
      @Functor.OplaxMonoidal.η _ _ _ _ _ _ F adjF.leftAdjointOplaxMonoidal)
    (hηG : Functor.OplaxMonoidal.η G =
      @Functor.OplaxMonoidal.η _ _ _ _ _ _ G adjG.leftAdjointOplaxMonoidal) :
    Functor.OplaxMonoidal.η (F ⋙ G) =
      @Functor.OplaxMonoidal.η _ _ _ _ _ _ (F ⋙ G) (adjF.comp adjG).leftAdjointOplaxMonoidal := by
  apply ((adjF.comp adjG).homEquiv (𝟙_ A) (𝟙_ C)).injective
  rw [Adjunction.leftAdjointOplaxMonoidal_η, Equiv.apply_symm_apply,
    Functor.OplaxMonoidal.comp_η, Adjunction.comp_homEquiv, Equiv.trans_apply,
    adjG.homEquiv_naturality_left, adjF.homEquiv_naturality_right,
    hηF, hηG, Adjunction.leftAdjointOplaxMonoidal_η,
    Adjunction.leftAdjointOplaxMonoidal_η]
  dsimp only [Functor.comp_obj]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  simp only [Adjunction.comp_unit_app, Functor.LaxMonoidal.comp_ε, Category.assoc]

/-- For a composite adjunction, the oplax tensor comparison of the composite left adjoint,
from the composite monoidal structure, agrees with the comparison induced by the composite
adjunction, provided each factor's oplax comparison agrees with its induced one. -/
@[blueprint "CategoryTheory.Adjunction.comp_leftAdjointOplaxMonoidal_δ"]
theorem comp_leftAdjointOplaxMonoidal_δ
    {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory C]
    {F : A ⥤ B} {RF : B ⥤ A} (adjF : F ⊣ RF)
    {G : B ⥤ C} {RG : C ⥤ B} (adjG : G ⊣ RG)
    [RF.LaxMonoidal] [RG.LaxMonoidal] [F.Monoidal] [G.Monoidal]
    (hδF : ∀ X Y, Functor.OplaxMonoidal.δ F X Y =
      @Functor.OplaxMonoidal.δ _ _ _ _ _ _ F adjF.leftAdjointOplaxMonoidal X Y)
    (hδG : ∀ X Y, Functor.OplaxMonoidal.δ G X Y =
      @Functor.OplaxMonoidal.δ _ _ _ _ _ _ G adjG.leftAdjointOplaxMonoidal X Y)
    (X Y : A) :
    Functor.OplaxMonoidal.δ (F ⋙ G) X Y =
      @Functor.OplaxMonoidal.δ _ _ _ _ _ _ (F ⋙ G) (adjF.comp adjG).leftAdjointOplaxMonoidal X Y := by
  apply ((adjF.comp adjG).homEquiv (X ⊗ Y) ((F ⋙ G).obj X ⊗ (F ⋙ G).obj Y)).injective
  rw [Adjunction.leftAdjointOplaxMonoidal_δ, Equiv.apply_symm_apply,
    Functor.OplaxMonoidal.comp_δ, Adjunction.comp_homEquiv, Equiv.trans_apply,
    adjG.homEquiv_naturality_left, adjF.homEquiv_naturality_right,
    hδF X Y, hδG (F.obj X) (F.obj Y),
    Adjunction.leftAdjointOplaxMonoidal_δ, Adjunction.leftAdjointOplaxMonoidal_δ]
  dsimp only [Functor.comp_obj]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  simp only [Adjunction.comp_unit_app, Functor.LaxMonoidal.comp_μ, RF.map_comp, Category.assoc]
  rw [← Functor.LaxMonoidal.μ_natural_assoc, ← Category.assoc, tensorHom_comp_tensorHom]

end CategoryTheory.Adjunction

