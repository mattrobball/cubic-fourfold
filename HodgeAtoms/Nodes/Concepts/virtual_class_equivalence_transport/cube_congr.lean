module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_map
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_map.api

public section

open CategoryTheory Bicategory TauCeti.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {D : Type*} [Category* D]
  {M₁ M₂ C₁ C₂ B₁ B₂ : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{0, 1}}

/-- Replacing the map of first factors by an isomorphic one changes `twoFiberProductCubeMap` only
up to isomorphism. -/
theorem twoFiberProductCubeMap_congr_left (p₁ : M₁ ⟶ B₁) (q₁ : C₁ ⟶ B₁) (p₂ : M₂ ⟶ B₂)
    (q₂ : C₂ ⟶ B₂) {m m' : M₂ ⟶ M₁} (μ : m ≅ m') (c : C₂ ⟶ C₁) (b : B₂ ⟶ B₁)
    (e : m ≫ p₁ ≅ p₂ ≫ b) (d : c ≫ q₁ ≅ q₂ ≫ b) :
    Nonempty (twoFiberProductCubeMap p₁ q₁ p₂ q₂ m c b e d ≅
      twoFiberProductCubeMap p₁ q₁ p₂ q₂ m' c b (whiskerRightIso μ.symm p₁ ≪≫ e) d) := by
  rw [twoFiberProductCubeMap_def, twoFiberProductCubeMap_def]
  refine ⟨twoFiberProduct.isoMk p₁ q₁
    ((twoFiberProduct.liftCompFst p₁ q₁ _ _ _) ≪≫ whiskerLeftIso (twoFiberProduct.fst p₂ q₂) μ ≪≫
      (twoFiberProduct.liftCompFst p₁ q₁ _ _ _).symm)
    ((twoFiberProduct.liftCompSnd p₁ q₁ _ _ _) ≪≫ (twoFiberProduct.liftCompSnd p₁ q₁ _ _ _).symm)
    ?_⟩
  -- Absorb the `2`-cells `iso` of the two fibre products into the gluing cells: both sides are
  -- lifts, and `whiskerLeft_lift_iso_hom` rewrites the restriction of `iso` along a lift.
  simp only [twoFiberProduct.whiskerLeft_lift_iso_hom, Iso.trans_hom, Iso.symm_hom,
    CategoryTheory.Bicategory.comp_whiskerRight, Category.assoc,
    Iso.hom_inv_id_assoc, Iso.hom_inv_id,
    CategoryTheory.Bicategory.inv_hom_whiskerRight_assoc,
    Category.comp_id]
  -- The outer lift and the right fibre factor are isomorphisms, so they cancel.
  rw [← Bicategory.whiskerRightIso_hom (twoFiberProduct.liftCompFst p₁ q₁
      (twoFiberProduct.fst p₂ q₂ ≫ m) (twoFiberProduct.snd p₂ q₂ ≫ c)
      (twoFiberProductCubeCell p₁ q₁ p₂ q₂ m c b e d)) p₁,
    ← Bicategory.whiskerRightIso_inv (twoFiberProduct.liftCompSnd p₁ q₁
      (twoFiberProduct.fst p₂ q₂ ≫ m') (twoFiberProduct.snd p₂ q₂ ≫ c)
      (twoFiberProductCubeCell p₁ q₁ p₂ q₂ m' c b (whiskerRightIso μ.symm p₁ ≪≫ e) d)) q₁]
  rw [Iso.cancel_iso_hom_left _ _ _]
  rw [← Category.assoc]
  rw [Iso.cancel_iso_inv_right _ _ _]
  -- The cell of `m'` restricted along `μ` equals the cell of `m`: unfold and cancel `μ`.
  rw [twoFiberProductCubeCell_def]
  rw [twoFiberProductCubeCell_def]
  simp only [Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, Iso.trans_hom,
    Iso.symm_hom,
    CategoryTheory.Bicategory.whiskerLeft_comp, Category.assoc,
    Iso.inv_hom_id_assoc,
    CategoryTheory.Bicategory.whisker_assoc]
  simp only [← Category.assoc]
  rw [Category.assoc ((α_ (twoFiberProduct.fst p₂ q₂) m p₁).hom)
    (twoFiberProduct.fst p₂ q₂ ◁ μ.hom ▷ p₁) (twoFiberProduct.fst p₂ q₂ ◁ μ.inv ▷ p₁),
    ← CategoryTheory.Bicategory.whiskerLeft_comp,
    ← CategoryTheory.Bicategory.comp_whiskerRight μ.hom μ.inv p₁, Iso.hom_inv_id,
    CategoryTheory.Bicategory.id_whiskerRight, CategoryTheory.Bicategory.whiskerLeft_id,
    Category.comp_id, Category.assoc]

/-- The map of 2-fibre products with the same factors that only changes `p₂` into an isomorphic
map `p₁` is a `twoFiberProductCubeMap` with three identity maps. -/
theorem twoFiberProduct_lift_iso_cubeMap {M C B : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (p₁ p₂ : M ⟶ B) (q : C ⟶ B) (ep : p₂ ≅ p₁) :
    Nonempty (twoFiberProduct.lift p₁ q (twoFiberProduct.fst p₂ q) (twoFiberProduct.snd p₂ q)
        (whiskerLeftIso (twoFiberProduct.fst p₂ q) ep.symm ≪≫ twoFiberProduct.iso p₂ q) ≅
      twoFiberProductCubeMap p₁ q p₂ q (𝟙 M) (𝟙 C) (𝟙 B)
        ((λ_ p₁) ≪≫ ep.symm ≪≫ (ρ_ p₂).symm) ((λ_ q) ≪≫ (ρ_ q).symm)) := by
  rw [twoFiberProductCubeMap_def]
  refine ⟨twoFiberProduct.isoMk p₁ q
    ((twoFiberProduct.liftCompFst p₁ q (twoFiberProduct.fst p₂ q)
        (twoFiberProduct.snd p₂ q)
        (whiskerLeftIso (twoFiberProduct.fst p₂ q) ep.symm ≪≫ twoFiberProduct.iso p₂ q)) ≪≫
      (ρ_ (twoFiberProduct.fst p₂ q)).symm ≪≫
      (twoFiberProduct.liftCompFst p₁ q (twoFiberProduct.fst p₂ q ≫ 𝟙 M)
        (twoFiberProduct.snd p₂ q ≫ 𝟙 C)
        (twoFiberProductCubeCell p₁ q p₂ q (𝟙 M) (𝟙 C) (𝟙 B)
          ((λ_ p₁) ≪≫ ep.symm ≪≫ (ρ_ p₂).symm) ((λ_ q) ≪≫ (ρ_ q).symm))).symm)
    ((twoFiberProduct.liftCompSnd p₁ q (twoFiberProduct.fst p₂ q)
        (twoFiberProduct.snd p₂ q)
        (whiskerLeftIso (twoFiberProduct.fst p₂ q) ep.symm ≪≫ twoFiberProduct.iso p₂ q)) ≪≫
      (ρ_ (twoFiberProduct.snd p₂ q)).symm ≪≫
      (twoFiberProduct.liftCompSnd p₁ q (twoFiberProduct.fst p₂ q ≫ 𝟙 M)
        (twoFiberProduct.snd p₂ q ≫ 𝟙 C)
        (twoFiberProductCubeCell p₁ q p₂ q (𝟙 M) (𝟙 C) (𝟙 B)
          ((λ_ p₁) ≪≫ ep.symm ≪≫ (ρ_ p₂).symm) ((λ_ q) ≪≫ (ρ_ q).symm))).symm)
    ?_⟩
  simp only [twoFiberProduct.whiskerLeft_lift_iso_hom, Iso.trans_hom, Iso.symm_hom,
    CategoryTheory.Bicategory.comp_whiskerRight, Category.assoc,
    Iso.hom_inv_id_assoc, Iso.hom_inv_id,
    CategoryTheory.Bicategory.inv_hom_whiskerRight_assoc,
    Category.comp_id]
  -- The outer lift and the right factor are isomorphisms, so they cancel.
  rw [← Bicategory.whiskerRightIso_hom (twoFiberProduct.liftCompFst p₁ q
      (twoFiberProduct.fst p₂ q) (twoFiberProduct.snd p₂ q)
      (twoFiberProduct.fst p₂ q ◁ᵢ ep.symm ≪≫ twoFiberProduct.iso p₂ q)) p₁,
    ← Bicategory.whiskerRightIso_inv (twoFiberProduct.liftCompSnd p₁ q
      (twoFiberProduct.fst p₂ q ≫ 𝟙 M) (twoFiberProduct.snd p₂ q ≫ 𝟙 C)
      (twoFiberProductCubeCell p₁ q p₂ q (𝟙 M) (𝟙 C) (𝟙 B)
        ((λ_ p₁) ≪≫ ep.symm ≪≫ (ρ_ p₂).symm) ((λ_ q) ≪≫ (ρ_ q).symm))) q]
  rw [Iso.cancel_iso_hom_left _ _ _]
  simp only [← Category.assoc]
  rw [Iso.cancel_iso_inv_right _ _ _]
  rw [twoFiberProductCubeCell_def]
  simp only [Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, Iso.trans_hom,
    Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    CategoryTheory.Bicategory.whiskerLeft_comp,
    Category.assoc]
  -- The right unitor triangle collapses the two inner factors at `q`.
  rw [CategoryTheory.Bicategory.triangle_assoc_comp_left_inv]
  -- The left unitor triangle collapses the two outer factors.
  rw [CategoryTheory.Bicategory.triangle_assoc_comp_right_inv_assoc]
  rw [← Category.assoc (twoFiberProduct.fst p₂ q ◁ (λ_ p₁).inv)
    (twoFiberProduct.fst p₂ q ◁ (λ_ p₁).hom) _]
  rw [CategoryTheory.Bicategory.whiskerLeft_inv_hom, Category.id_comp]
  -- The remaining middle chain collapses to the cell itself.
  simp only [CategoryTheory.Bicategory.whiskerLeft_rightUnitor_inv,
    CategoryTheory.Bicategory.whiskerLeft_rightUnitor,
    Category.assoc, Iso.hom_inv_id_assoc]
  rw [CategoryTheory.Bicategory.rightUnitor_naturality_assoc]
  simp only [Iso.inv_hom_id_assoc]

end HodgeAtoms.Stack
