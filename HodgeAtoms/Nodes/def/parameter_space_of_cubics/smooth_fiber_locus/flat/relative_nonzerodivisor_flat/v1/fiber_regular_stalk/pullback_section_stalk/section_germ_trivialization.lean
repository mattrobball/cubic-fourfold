module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! # A local trivialization on germs of a section

The stalk isomorphism is obtained by applying the stalk functor to the
trivialization and composing with the canonical restriction comparisons.
The scalar identity below also records its linearity over the local ring.
-/

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme

namespace HodgeAtoms

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The actual sheaf morphism associated to a section acts on the stalk by scalar
multiplication by its germ, using the canonical comparison for the unit module. -/
@[blueprint "def.parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.fiber_regular_stalk.pullback_section_stalk.section_germ_trivialization.section_morphism_stalk"]
theorem section_morphism_stalk (X : Scheme) (L : X.Modules) (σ : L.sections)
    (x : X) (b : X.presheaf.stalk x) :
    let OX : X.Modules := SheafOfModules.unit X.ringCatSheaf
    let : Module (X.presheaf.stalk x) (L.presheaf.stalk x) := by
      change Module (X.presheaf.stalk x)
        ↑(TopCat.Presheaf.stalk (show PresheafOfModules
          (X.presheaf ⋙ forget₂ CommRingCat RingCat) from L.val).presheaf x)
      infer_instance
    let c : OX.presheaf.stalk x ≅ AddCommGrpCat.of (X.presheaf.stalk x) :=
      (preservesColimitIso (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)
        ((OpenNhds.inclusion x).op ⋙ X.presheaf)).symm
    let m : OX ⟶ L := L.unitHomEquiv.symm σ
    (c.inv ≫ (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map m.mapPresheaf) b =
      b • L.presheaf.Γgerm x (σ.val (op ⊤)) := by
  dsimp only
  let OX : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let c : OX.presheaf.stalk x ≅ AddCommGrpCat.of (X.presheaf.stalk x) :=
    (preservesColimitIso (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)
      ((OpenNhds.inclusion x).op ⋙ X.presheaf)).symm
  obtain ⟨W, hxW, r, rfl⟩ := X.presheaf.exists_germ_eq b
  have hc : c.hom (OX.presheaf.germ W x hxW r) = X.presheaf.germ W x hxW r := by
    change (colimit.ι (((OpenNhds.inclusion x).op ⋙ X.presheaf) ⋙
      forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat) (op ⟨W, hxW⟩) ≫
      (preservesColimitIso (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)
        ((OpenNhds.inclusion x).op ⋙ X.presheaf)).inv) r = _
    rw [ι_preservesColimitIso_inv]
    rfl
  have hci : c.inv (X.presheaf.germ W x hxW r) = OX.presheaf.germ W x hxW r := by
    rw [← hc]
    exact ConcreteCategory.congr_hom c.hom_inv_id _
  change (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
    (show OX ⟶ L from L.unitHomEquiv.symm σ).mapPresheaf
      (c.inv (X.presheaf.germ W x hxW r)) = _
  rw [hci, TopCat.Presheaf.stalkFunctor_map_germ_apply]
  change L.presheaf.germ W x hxW
    ((r : X.ringCatSheaf.obj.obj (op W)) • σ.eval (op W)) = _
  erw [PresheafOfModules.germ_smul (R := X.presheaf) L.val]
  congr 1
  change L.presheaf.germ W x hxW (σ.val (op W)) = _
  erw [← PresheafOfModules.sections_property σ
    (homOfLE (show W ≤ ⊤ from le_top)).op]
  exact L.presheaf.Γgerm_res_apply (U := W) x hxW (σ.val (op ⊤))


end HodgeAtoms
