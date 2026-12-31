module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map mapCompIso)

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- An isomorphism of slice extensions over a common target gives an
isomorphism of the underlying families over the identity of each test. -/
theorem verticalSliceCell {S : Scheme.{0}}
    {F G H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    {C : SchPseudofunctor.{0}} (a : C ⟶ sliceExtension F) (b : C ⟶ sliceExtension G)
    (p : F ⟶ H) (q : G ⟶ H)
    (e : a ≫ sliceExtensionMap p ≅ b ≫ sliceExtensionMap q) :
    let X := map a ⋙ sliceExtensionTotalComparison F
    let Y := map b ⋙ sliceExtensionTotalComparison G
    ∃ i : X ⋙ map p ≅ Y ⋙ map q, ∀ x,
      (i.hom.app x).base.left =
        eqToHom (((map a).obj x).fiber.2.trans ((map b).obj x).fiber.2.symm) := by
  intro X Y
  let u := sliceExtensionTotalComparison H
  let j := (mapCompIso a (sliceExtensionMap p)).symm ≪≫ coGrothendieckMapIso e ≪≫
    mapCompIso b (sliceExtensionMap q)
  let i : X ⋙ map p ≅ Y ⋙ map q :=
    Functor.isoWhiskerLeft (map a) (sliceMapE p).symm ≪≫ Functor.isoWhiskerRight j u ≪≫
      Functor.isoWhiskerLeft (map b) (sliceMapE q)
  refine ⟨i, fun x => ?_⟩
  have h := sliceExtensionTotalComparison_map_base_left H (j.hom.app x)
  have hj : (j.hom.app x).base = 𝟙 x.base := by
    simp only [j, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, coGrothendieckMapIso_hom_app]
    change 𝟙 x.base ≫ 𝟙 x.base ≫ 𝟙 x.base = _
    simp
  rw [hj] at h
  change 𝟙 _ ≫ ((u.map (j.hom.app x)).base.left ≫ 𝟙 _) = _
  rw [Category.id_comp, Category.comp_id]
  rw [← cancel_epi (eqToHom ((map a).obj x).fiber.2.symm),
    ← cancel_mono (eqToHom ((map b).obj x).fiber.2), Category.assoc]
  refine h.trans ?_
  rw [eqToHom_trans, eqToHom_trans, eqToHom_refl]
  rfl

end HodgeAtoms.Stack
