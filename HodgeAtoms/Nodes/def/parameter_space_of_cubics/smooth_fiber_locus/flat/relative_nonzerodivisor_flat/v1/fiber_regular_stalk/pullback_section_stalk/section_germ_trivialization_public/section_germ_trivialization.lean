module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.fiber_regular_stalk.pullback_section_stalk.section_germ_trivialization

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
@[blueprint "def.parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.fiber_regular_stalk.pullback_section_stalk.section_germ_trivialization"]
theorem section_germ_trivialization
    (X : Scheme) (L : X.Modules) (σ : L.sections) (U : X.Opens)
    (E : L.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)
    (x : U.toScheme) :
    let OX : X.Modules := SheafOfModules.unit X.ringCatSheaf
    let B := X.presheaf.stalk (U.ι x)
    let : Module B (L.presheaf.stalk (U.ι x)) := by
      change Module (X.presheaf.stalk (U.ι x))
        ↑(TopCat.Presheaf.stalk (show PresheafOfModules (X.presheaf ⋙ forget₂ CommRingCat RingCat) from L.val).presheaf (U.ι x))
      infer_instance
    let c : OX.presheaf.stalk (U.ι x) ≅ AddCommGrpCat.of B :=
      (preservesColimitIso (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)
        ((OpenNhds.inclusion (U.ι x)).op ⋙ X.presheaf)).symm
    let E' := E ≪≫ (Modules.restrictUnitIso U.ι).symm
    let Ex : L.presheaf.stalk (U.ι x) ≅ AddCommGrpCat.of (X.presheaf.stalk (U.ι x)) := ((Modules.restrictStalkNatIso U.ι x).app L).symm ≪≫
      (Modules.toPresheaf U.toScheme ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat x).mapIso E' ≪≫
      (Modules.restrictStalkNatIso U.ι x).app OX ≪≫ c
    let V := U.ι ''ᵁ (⊤ : U.toScheme.Opens)
    let σU := (L.restrictAppIso U.ι ⊤).inv (σ.val (op V))
    let t : B := X.presheaf.germ V (U.ι x) (by exact ⟨x, trivial, rfl⟩)
      ((U.ι.appIso ⊤).inv (E.hom.app ⊤ σU))
    let m : OX ⟶ L := L.unitHomEquiv.symm σ
    let mx := c.inv ≫ (TopCat.Presheaf.stalkFunctor AddCommGrpCat (U.ι x)).map m.mapPresheaf
    (∀ (b : B) (v : L.presheaf.stalk (U.ι x)), Ex.hom (b • v) = b * Ex.hom v) ∧
      Ex.hom (L.presheaf.Γgerm (U.ι x) (σ.val (op ⊤))) = t ∧
      ∀ b : B, Ex.hom (mx b) = b * t := by
  dsimp only
  let OX : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let c : OX.presheaf.stalk (U.ι x) ≅ AddCommGrpCat.of (X.presheaf.stalk (U.ι x)) :=
    (preservesColimitIso (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)
    ((OpenNhds.inclusion (U.ι x)).op ⋙ X.presheaf)).symm
  let E' := E ≪≫ (Modules.restrictUnitIso U.ι).symm
  let Ex : L.presheaf.stalk (U.ι x) ≅ AddCommGrpCat.of (X.presheaf.stalk (U.ι x)) := ((Modules.restrictStalkNatIso U.ι x).app L).symm ≪≫
    (Modules.toPresheaf U.toScheme ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat x).mapIso E' ≪≫
    (Modules.restrictStalkNatIso U.ι x).app OX ≪≫ c
  have hc (W : X.Opens) (hx : U.ι x ∈ W) (r : Γ(X, W)) :
      c.hom (OX.presheaf.germ W (U.ι x) hx r) = X.presheaf.germ W (U.ι x) hx r := by
    change (OX.presheaf.germ W (U.ι x) hx ≫ c.hom) r = _
    change (colimit.ι (((OpenNhds.inclusion (U.ι x)).op ⋙ X.presheaf) ⋙
      forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat) (op ⟨W, hx⟩) ≫
      (preservesColimitIso (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)
        ((OpenNhds.inclusion (U.ι x)).op ⋙ X.presheaf)).inv) r = _
    rw [ι_preservesColimitIso_inv]
    rfl
  have he (W : U.toScheme.Opens) (hx : x ∈ W)
      (s : Γ(L, U.ι ''ᵁ W)) :
      Ex.hom (L.presheaf.germ (U.ι ''ᵁ W) (U.ι x) (by exact ⟨x, hx, rfl⟩) s) =
        X.presheaf.germ (U.ι ''ᵁ W) (U.ι x) (by exact ⟨x, hx, rfl⟩)
          ((U.ι.appIso W).inv (E.hom.app W ((L.restrictAppIso U.ι W).inv s))) := by
    change (L.presheaf.germ _ _ _ ≫ Ex.hom) s = _
    simp only [Ex, Iso.trans_hom, Iso.symm_hom,
      Functor.mapIso_hom, Functor.comp_map, ← Category.assoc]
    erw [Modules.germ_restrictStalkNatIso_inv_app (U := W) U.ι x L hx,
      TopCat.Presheaf.stalkFunctor_map_germ]
    simp only [Category.assoc]
    erw [← Category.assoc ((OX.restrict U.ι).presheaf.germ W x hx),
      Modules.germ_restrictStalkNatIso_hom_app]
    change c.hom (OX.presheaf.germ _ _ _ ((E'.hom.app W) s)) = _
    rw [hc]
    rfl
  have hσ : Ex.hom (L.presheaf.Γgerm (U.ι x) (σ.val (op ⊤))) =
      X.presheaf.germ (U.ι ''ᵁ (⊤ : U.toScheme.Opens)) (U.ι x)
        (by exact ⟨x, trivial, rfl⟩)
        ((U.ι.appIso ⊤).inv (E.hom.app ⊤
          ((L.restrictAppIso U.ι ⊤).inv (σ.val (op (U.ι ''ᵁ ⊤)))))) := by
    rw [← he ⊤ trivial]
    congr 1
    have hs := PresheafOfModules.sections_property σ
      (homOfLE (show U.ι ''ᵁ (⊤ : U.toScheme.Opens) ≤ ⊤ from le_top)).op
    rw [← hs]
    exact (L.presheaf.Γgerm_res_apply (U := U.ι ''ᵁ (⊤ : U.toScheme.Opens)) (U.ι x) (by exact ⟨x, trivial, rfl⟩)
      (σ.val (op ⊤))).symm
  let : Module (X.presheaf.stalk (U.ι x)) (L.presheaf.stalk (U.ι x)) := by
    change Module (X.presheaf.stalk (U.ι x))
      ↑(TopCat.Presheaf.stalk (show PresheafOfModules
        (X.presheaf ⋙ forget₂ CommRingCat RingCat) from L.val).presheaf (U.ι x))
    infer_instance
  have hloc (V : X.Opens) (hV : V ≤ U) (hx : U.ι x ∈ V)
      (r : Γ(X, V)) (s : Γ(L, V)) :
      Ex.hom (L.presheaf.germ V (U.ι x) hx (r • s)) =
        X.presheaf.germ V (U.ι x) hx r * Ex.hom (L.presheaf.germ V (U.ι x) hx s) := by
    have hv : U.ι ''ᵁ U.ι ⁻¹ᵁ V = V := by
      simp [Scheme.Hom.image_preimage_eq_opensRange_inf, inf_eq_right.mpr hV]
    obtain ⟨W, rfl⟩ : ∃ W, U.ι ''ᵁ W = V := ⟨_, hv⟩
    have hxW : x ∈ W := by
      obtain ⟨y, hy, he⟩ := hx
      have hxy : y = x := U.ι.isOpenEmbedding.injective he
      simpa [hxy] using hy
    rw [he W hxW, he W hxW, ← map_mul]
    congr 1
    have ht := congrArg
      (fun f : Γ(L, U.ι ''ᵁ W) ⟶ Γ(L.restrict U.ι, W) => f s)
      (Modules.smul_restrictAppIso_inv U.ι L W r)
    change (L.restrictAppIso U.ι W).inv (r • s) =
      (U.ι.appIso W).hom r • (L.restrictAppIso U.ι W).inv s at ht
    rw [ht, Modules.Hom.app_smul]
    change (U.ι.appIso W).inv ((U.ι.appIso W).hom r * _) = _
    rw [map_mul, ← ConcreteCategory.comp_apply, Iso.hom_inv_id]
    rfl
  have hlin (b : X.presheaf.stalk (U.ι x)) (v : L.presheaf.stalk (U.ι x)) :
      Ex.hom (b • v) = b * Ex.hom v := by
    obtain ⟨V, hV, hxV, r, rfl⟩ := X.presheaf.exists_le_germ_eq b
      (V := U) (show U.ι x ∈ U from x.property)
    obtain ⟨W, hW, hxW, s, rfl⟩ := L.presheaf.exists_le_germ_eq v hxV
    rw [← X.presheaf.germ_res_apply (homOfLE hW) (U.ι x) hxW r]
    erw [← PresheafOfModules.germ_smul (R := X.presheaf) L.val]
    exact hloc W (hW.trans hV) hxW _ s
  refine ⟨hlin, hσ, ?_⟩
  intro b
  have hm := section_morphism_stalk X L σ (U.ι x) b
  change (c.inv ≫ (TopCat.Presheaf.stalkFunctor AddCommGrpCat (U.ι x)).map
    (show OX ⟶ L from L.unitHomEquiv.symm σ).mapPresheaf) b =
      b • L.presheaf.Γgerm (U.ι x) (σ.val (op ⊤)) at hm
  change Ex.hom ((c.inv ≫ (TopCat.Presheaf.stalkFunctor AddCommGrpCat (U.ι x)).map
    (show OX ⟶ L from L.unitHomEquiv.symm σ).mapPresheaf) b) = _
  rw [hm, hlin, hσ]

end HodgeAtoms
