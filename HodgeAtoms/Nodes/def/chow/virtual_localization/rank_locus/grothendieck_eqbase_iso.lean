module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.defs

public noncomputable section

open CategoryTheory
open scoped Bicategory

namespace HodgeAtoms.Stack

/-- Left cancellation in `Pseudofunctor.Grothendieck` by a morphism with invertible fibre. -/
lemma grothendieck_cancel_left {C : Type*} [Category C]
    {F : LocallyDiscrete C ⥤ᵖ Cat} {x y z : Pseudofunctor.Grothendieck F}
    (m : x ⟶ y) [IsIso m.fiber] {f g : y ⟶ z}
    (hb : f.base = g.base) (h : m ≫ f = m ≫ g) : f = g := by
  rcases f with ⟨fb, ff⟩
  rcases g with ⟨gb, gf⟩
  dsimp at hb
  subst hb
  have hfeq := Pseudofunctor.Grothendieck.Hom.congr h
  simp only [Pseudofunctor.Grothendieck.categoryStruct_comp_fiber,
    Pseudofunctor.Grothendieck.categoryStruct_comp_base, eqToHom_refl] at hfeq
  erw [Category.id_comp] at hfeq
  haveI : IsIso ((F.mapComp m.base.toLoc fb.toLoc).hom.toNatTrans.app x.fiber) := inferInstance
  haveI : IsIso ((F.map fb.toLoc).toFunctor.map m.fiber) := Functor.map_isIso _ _
  have hff : ff = gf := (cancel_epi _).mp ((cancel_epi _).mp hfeq)
  subst hff
  rfl

/-- A morphism in `Pseudofunctor.Grothendieck` over `eqToHom hxy` with an isomorphism on the fibre is an isomorphism. -/
lemma grothendieck_isIso_of_eqBase {C : Type*} [Category C]
    {F : LocallyDiscrete C ⥤ᵖ Cat} {x y : Pseudofunctor.Grothendieck F}
    (hxy : x.base = y.base) (φ : x ⟶ y) (hb : φ.base = eqToHom hxy) [IsIso φ.fiber] : IsIso φ := by
  rcases x with ⟨bx, fx⟩
  rcases y with ⟨by_, fy⟩
  dsimp at hxy hb
  subst hxy
  simp only [eqToHom_refl] at hb
  rcases φ with ⟨fb, ff⟩
  dsimp at hb
  subst hb
  haveI : IsIso ff := ‹IsIso _›
  let mId := F.mapId ⟨bx⟩
  let ψ : (⟨bx, fy⟩ : Pseudofunctor.Grothendieck F) ⟶ ⟨bx, fx⟩ :=
    ⟨𝟙 bx, mId.hom.toNatTrans.app fy ≫ inv ff ≫ mId.hom.toNatTrans.app fx⟩
  have hhom_inv : (⟨𝟙 bx, ff⟩ : (⟨bx, fx⟩ : Pseudofunctor.Grothendieck F) ⟶ ⟨bx, fy⟩) ≫ ψ = 𝟙 _ := by
    refine Pseudofunctor.Grothendieck.Hom.ext _ _ (Category.comp_id _) ?_
    simp only [eqToHom_refl, Category.id_comp, Pseudofunctor.Grothendieck.categoryStruct_comp_fiber,
      Pseudofunctor.Grothendieck.categoryStruct_id_fiber, ψ, mId]
    have hnat : (F.map (𝟙 bx).toLoc).toFunctor.map ff ≫ (F.mapId ⟨bx⟩).hom.toNatTrans.app fy =
        (F.mapId ⟨bx⟩).hom.toNatTrans.app ((F.map (𝟙 bx).toLoc).toFunctor.obj fx) ≫ ff :=
      (F.mapId ⟨bx⟩).hom.toNatTrans.naturality ff
    erw [← Category.assoc ((F.map (𝟙 bx).toLoc).toFunctor.map ff), hnat, Category.assoc,
      IsIso.hom_inv_id_assoc]
    simp [F.mapComp_id_right_hom_app, Bicategory.Strict.rightUnitor_eqToIso,
      PrelaxFunctor.map₂_eqToHom, ← reassoc_of% Cat.Hom₂.comp_app]
    erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  refine ⟨⟨ψ, hhom_inv, ?_⟩⟩
  refine grothendieck_cancel_left (⟨𝟙 bx, ff⟩ : (⟨bx, fx⟩ : Pseudofunctor.Grothendieck F) ⟶ ⟨bx, fy⟩) (by simp [ψ]) ?_
  rw [← Category.assoc, hhom_inv, Category.id_comp, Category.comp_id]


end HodgeAtoms.Stack
