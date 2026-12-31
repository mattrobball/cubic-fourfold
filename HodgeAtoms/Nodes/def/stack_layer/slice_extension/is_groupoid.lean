module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.Pseudofunctor.CoGrothendieck CategoryTheory.Functor
open scoped Bicategory

set_option linter.style.haveILetI false

noncomputable section

universe w w' v₁ u₁

namespace HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension

variable {C : Type u₁} [Category.{v₁} C] {S : C}

variable {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}


lemma aux_mapId {K : Cat.{w, w'}} {G : K ⟶ K} (e : G ≅ 𝟙 K) {x : K} (y : K)
    (f : x ⟶ G.toFunctor.obj y) :
    f = ((f ≫ e.hom.toNatTrans.app y) ≫ e.inv.toNatTrans.app y) ≫ 𝟙 _ := by
  simp

/-- In `∫ᶜ F`, a morphism over the identity is an iso when the relevant fibre category
is a groupoid. -/
lemma isIso_of_base_eq_id {S' : Over S} [IsGroupoid (F.obj ⟨op S'⟩)]
    {x y : F.obj ⟨op S'⟩} (ψ : (⟨S', x⟩ : ∫ᶜ F) ⟶ ⟨S', y⟩) (hb : ψ.base = 𝟙 S') : IsIso ψ := by
  obtain ⟨base, fiber⟩ := ψ
  dsimp only at hb
  subst hb
  have : (⟨𝟙 S', fiber⟩ : (⟨S', x⟩ : ∫ᶜ F) ⟶ ⟨S', y⟩) =
      (Pseudofunctor.CoGrothendieck.ι F S').map
        (fiber ≫ (F.mapId ⟨op S'⟩).hom.toNatTrans.app y) := by
    fapply Pseudofunctor.CoGrothendieck.Hom.ext
    · rfl
    · exact aux_mapId (F.mapId ⟨op S'⟩) y fiber
  rw [this]
  exact Iso.isIso_hom ((Pseudofunctor.CoGrothendieck.ι F S').mapIso
    (asIso fiber ≪≫ (Cat.Hom.toNatIso (F.mapId ⟨op S'⟩)).app y))

/-- If every fibre of `F` is a groupoid, every fibre of its slice extension is a groupoid.
Library material: offer upstream. -/
@[blueprint "def.stack_layer.slice_extension.is_groupoid"]
theorem sliceExtension_isGroupoid (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)) (T : C) :
    IsGroupoid ((sliceExtension F).obj ⟨op T⟩) where
  all_isIso {a b} φ := by
    change ((totalProj F).Fiber T) at a b
    change a ⟶ b at φ
    let a₀ := SliceExtension.mk (SliceExtension.g a) (((SliceExtension.base_eq a).symm ▸ a.1.fiber))
    let b₀ := SliceExtension.mk (SliceExtension.g b) (((SliceExtension.base_eq b).symm ▸ b.1.fiber))
    have ha : a₀ = a := SliceExtension.mk_eta a
    have hb : b₀ = b := SliceExtension.mk_eta b
    let φ₀ : a₀ ⟶ b₀ := eqToHom ha ≫ φ ≫ eqToHom hb.symm
    have hφ₀ : IsIso φ₀ := by
      have hφ : φ₀.1.base.left = 𝟙 T := by
        have := φ₀.2
        have h := IsHomLift.fac' (totalProj F) (𝟙 T) φ₀.1
        simp at h
        exact h.trans (eqToHom_refl _ _)
      have : IsIso φ₀.1.base := by
        have : IsIso ((Over.forget S).map φ₀.1.base) := by
          rw [show (Over.forget S).map φ₀.1.base = 𝟙 T by exact hφ]
          exact Iso.isIso_hom (Iso.refl T)
        exact isIso_of_reflects_iso φ₀.1.base (Over.forget S)
      have hc : IsStronglyCartesian (Pseudofunctor.CoGrothendieck.forget F) φ₀.1.base
          (cartesianLift (b₀.1.fiber) φ₀.1.base) := isStronglyCartesian_homCartesianLift _ _
      let hβ : IsHomLift (Pseudofunctor.CoGrothendieck.forget F) φ₀.1.base φ₀.1 :=
        IsHomLift.map (Pseudofunctor.CoGrothendieck.forget F) φ₀.1
      let ψ := @IsStronglyCartesian.map _ _ _ _
        (Pseudofunctor.CoGrothendieck.forget F) _ _ _ _ φ₀.1.base
        (cartesianLift (b₀.1.fiber) φ₀.1.base) hc _ _ _ _ (Category.id_comp φ₀.1.base).symm
        φ₀.1 hβ
      have hψlift : IsHomLift (Pseudofunctor.CoGrothendieck.forget F) (𝟙 (Over.mk (SliceExtension.g a))) ψ :=
        @IsStronglyCartesian.map_isHomLift _ _ _ _
          (Pseudofunctor.CoGrothendieck.forget F) _ _ _ _ φ₀.1.base
          (cartesianLift (b₀.1.fiber) φ₀.1.base) hc _ _ _ _ (Category.id_comp φ₀.1.base).symm
          φ₀.1 hβ
      have hψfac : ψ ≫ cartesianLift (b₀.1.fiber) φ₀.1.base = φ₀.1 :=
        @IsStronglyCartesian.fac _ _ _ _
          (Pseudofunctor.CoGrothendieck.forget F) _ _ _ _ φ₀.1.base
          (cartesianLift (b₀.1.fiber) φ₀.1.base) hc _ _ _ _ (Category.id_comp φ₀.1.base).symm
          φ₀.1 hβ
      let : IsHomLift (Pseudofunctor.CoGrothendieck.forget F) (𝟙 (Over.mk (SliceExtension.g a))) ψ :=
        hψlift
      have hψ : ψ.base = 𝟙 _ := by
        have h := IsHomLift.fac' (Pseudofunctor.CoGrothendieck.forget F)
          (𝟙 (Over.mk (SliceExtension.g a))) ψ
        simp at h
        exact h.trans (eqToHom_refl _ _)
      have : IsGroupoid (F.obj ⟨op (Over.mk (SliceExtension.g a))⟩) := hF _
      have hIsoψ : IsIso ψ := isIso_of_base_eq_id ψ hψ
      have hIsoCart : IsIso (cartesianLift (b₀.1.fiber) φ₀.1.base) :=
        IsStronglyCartesian.isIso_of_base_isIso (Pseudofunctor.CoGrothendieck.forget F) φ₀.1.base _
      have h1 : IsIso φ₀.1 := by
        rw [← hψfac]
        exact IsIso.comp_isIso' hIsoψ hIsoCart
      haveI hLiftφ : IsHomLift (totalProj F) (𝟙 T) φ₀.1 := φ₀.2
      exact ⟨⟨⟨inv φ₀.1, inferInstance⟩, Fiber.hom_ext (IsIso.hom_inv_id φ₀.1),
        Fiber.hom_ext (IsIso.inv_hom_id φ₀.1)⟩⟩
    have hφ : φ = eqToHom ha.symm ≫ φ₀ ≫ eqToHom hb := by
      simp [φ₀, Category.assoc]
    rw [hφ]
    exact IsIso.comp_isIso' (instIsIsoEqToHom ha.symm)
      (IsIso.comp_isIso' hφ₀ (instIsIsoEqToHom hb))

end HodgeAtoms.Stack
