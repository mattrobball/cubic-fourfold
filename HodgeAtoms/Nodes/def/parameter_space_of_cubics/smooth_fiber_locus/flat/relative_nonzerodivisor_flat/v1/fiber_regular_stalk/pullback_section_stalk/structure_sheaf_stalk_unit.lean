module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

/-! # The structure-sheaf pullback on stalks

The canonical pullback-to-unit morphism gives a linear equivalence on stalks.
Its underlying additive map uses the filtered-colimit comparison with the
stalk of the structure sheaf.
-/

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme

namespace HodgeAtoms

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[blueprint "def.parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.fiber_regular_stalk.pullback_section_stalk.structure_sheaf_stalk_unit"]
theorem structure_sheaf_stalk_unit {X Y : Scheme} (g : Y ⟶ X) (y : Y) :
    let OX : X.Modules := SheafOfModules.unit X.ringCatSheaf
    let OY : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
    let gOX : Y.Modules := (Scheme.Modules.pullback g).obj OX
    let C := Y.presheaf.stalk y
    let : Module C (gOX.presheaf.stalk y) := by
      change Module (Y.presheaf.stalk y)
        ↑(TopCat.Presheaf.stalk (show PresheafOfModules
          (Y.presheaf ⋙ forget₂ CommRingCat RingCat) from gOX.val).presheaf y)
      infer_instance
    let unit_map : gOX ⟶ OY :=
      ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).symm
        (SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom)
    let c : OY.presheaf.stalk y ≅ AddCommGrpCat.of C :=
      (preservesColimitIso (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)
        ((OpenNhds.inclusion y).op ⋙ Y.presheaf)).symm
    ∃ lam : gOX.presheaf.stalk y ≃ₗ[C] C,
      ∀ v : gOX.presheaf.stalk y,
        c.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat y).map
          unit_map.mapPresheaf v) = lam v := by
  dsimp only
  let OX : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let OY : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
  let gOX : Y.Modules := (Scheme.Modules.pullback g).obj OX
  let : Module (Y.presheaf.stalk y) (gOX.presheaf.stalk y) := by
    change Module (Y.presheaf.stalk y)
      ↑(TopCat.Presheaf.stalk (show PresheafOfModules
        (Y.presheaf ⋙ forget₂ CommRingCat RingCat) from gOX.val).presheaf y)
    infer_instance
  let unit_map : gOX ⟶ OY :=
    ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).symm
      (SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom)
  let c : OY.presheaf.stalk y ≅ AddCommGrpCat.of (Y.presheaf.stalk y) :=
    (preservesColimitIso (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)
      ((OpenNhds.inclusion y).op ⋙ Y.presheaf)).symm
  have : (SheafOfModules.pushforward g.toRingCatSheafHom).IsRightAdjoint :=
    inferInstanceAs (Scheme.Modules.pushforward g).IsRightAdjoint
  have : IsIso unit_map := by
    have : PreservesLimit (Functor.empty X.Opens) (Opens.map g.base) := by
      apply preservesLimit_of_preserves_limit_cone
        (isTerminalTop : IsTerminal (⊤ : X.Opens))
      exact (isLimitMapConeEmptyConeEquiv (Opens.map g.base) ⊤).symm
        (isTerminalTop : IsTerminal (⊤ : Y.Opens))
    change IsIso (SheafOfModules.pullbackObjUnitToUnit g.toRingCatSheafHom)
    infer_instance
  let e : gOX.presheaf.stalk y ≅ AddCommGrpCat.of (Y.presheaf.stalk y) :=
    (Scheme.Modules.toPresheaf Y ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat y).mapIso
      (asIso unit_map) ≪≫ c
  have hc (U : Y.Opens) (hy : y ∈ U) (r : Γ(Y, U)) :
      c.hom (OY.presheaf.germ U y hy r) = Y.presheaf.germ U y hy r := by
    change (colimit.ι (((OpenNhds.inclusion y).op ⋙ Y.presheaf) ⋙
      forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat) (op ⟨U, hy⟩) ≫
      (preservesColimitIso (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)
        ((OpenNhds.inclusion y).op ⋙ Y.presheaf)).inv) r = _
    rw [ι_preservesColimitIso_inv]
    rfl
  have he (U : Y.Opens) (hy : y ∈ U) (s : Γ(gOX, U)) :
      e.hom (gOX.presheaf.germ U y hy s) =
        Y.presheaf.germ U y hy (unit_map.app U s) := by
    change c.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat y).map
      unit_map.mapPresheaf (gOX.presheaf.germ U y hy s)) = _
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
    exact hc U hy _
  have hlin (r : Y.presheaf.stalk y) (v : gOX.presheaf.stalk y) :
      e.hom (r • v) = r • e.hom v := by
    obtain ⟨U, hyU, a, rfl⟩ := Y.presheaf.exists_germ_eq r
    obtain ⟨V, hVU, hyV, s, rfl⟩ := gOX.presheaf.exists_le_germ_eq v hyU
    rw [← Y.presheaf.germ_res_apply (homOfLE hVU) y hyV a]
    erw [← PresheafOfModules.germ_smul (R := Y.presheaf) gOX.val]
    erw [he, he, Scheme.Modules.Hom.app_smul]
    exact map_mul (Y.presheaf.germ V y hyV).hom _ _
  refine ⟨{
    toFun := ConcreteCategory.hom e.hom
    invFun := ConcreteCategory.hom e.inv
    left_inv := fun v => ConcreteCategory.congr_hom e.hom_inv_id v
    right_inv := fun v => ConcreteCategory.congr_hom e.inv_hom_id v
    map_add' := fun a b => map_add (ConcreteCategory.hom e.hom) a b
    map_smul' := hlin }, ?_⟩
  intro v
  rfl

end HodgeAtoms
