module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

variable {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}

/-- For sheaves of S-modules M and N on (D, K), the sectionwise canonical bilinear map from the Cartesian product of underlying type sheaves to the underlying type sheaf of M ⊗ N commutes with restriction maps. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_bilinear_naturality"]
theorem moduleTensorBilinearSheafMapNaturality
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (S : Sheaf K CommRingCat.{w})
    (M N : SheafOfModules.{w} (ringCatSheaf S))
    {U V : Dᵒᵖ} (f : U ⟶ V) :
    (((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M ⊗
      (SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj N).obj.map f) ≫
      ↾(fun x => ((M.tensorUnderlyingIso N).inv.val.app V)
        (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf S).obj)).unit.app (M.val ⊗ N.val)).app V
          (((SemiCartesianMonoidalCategory.fst
              ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)
              ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj N)).hom.app V x) ⊗ₜ[S.obj.obj V]
            ((SemiCartesianMonoidalCategory.snd
              ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)
              ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj N)).hom.app V x)))) =
    ↾(fun x => ((M.tensorUnderlyingIso N).inv.val.app U)
        (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf S).obj)).unit.app (M.val ⊗ N.val)).app U
          (((SemiCartesianMonoidalCategory.fst
              ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)
              ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj N)).hom.app U x) ⊗ₜ[S.obj.obj U]
            ((SemiCartesianMonoidalCategory.snd
              ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)
              ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj N)).hom.app U x)))) ≫
      (((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj (M ⊗ N)).obj.map f) := by
  apply ConcreteCategory.hom_ext
  intro x
  simp only [CategoryTheory.comp_apply, TypeCat.ofHom_apply,
    Sheaf.cartesianMonoidalCategoryFst_hom, Sheaf.cartesianMonoidalCategorySnd_hom]
  -- Pointwise, the product of the underlying type sheaves restricts componentwise.
  let Mty := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
    sheafCompose K (forget AddCommGrpCat.{w})).obj M
  let Nty := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
    sheafCompose K (forget AddCommGrpCat.{w})).obj N
  have hfst :
      (fst Mty.obj Nty.obj).app V ((Mty ⊗ Nty).obj.map f x) =
        Mty.obj.map f ((fst Mty.obj Nty.obj).app U x) := by
    have hmap : (Mty ⊗ Nty).obj.map f = (Mty.obj ⊗ Nty.obj).map f := rfl
    have h0 := ConcreteCategory.congr_hom ((fst Mty.obj Nty.obj).naturality f) x
    simp only [CategoryTheory.comp_apply] at h0
    exact hmap ▸ h0
  have hsnd :
      (snd Mty.obj Nty.obj).app V ((Mty ⊗ Nty).obj.map f x) =
        Nty.obj.map f ((snd Mty.obj Nty.obj).app U x) := by
    have hmap : (Mty ⊗ Nty).obj.map f = (Mty.obj ⊗ Nty.obj).map f := rfl
    have h0 := ConcreteCategory.congr_hom ((snd Mty.obj Nty.obj).naturality f) x
    simp only [CategoryTheory.comp_apply] at h0
    exact hmap ▸ h0
  -- Substitute the componentwise restrictions inside the already-typed pure tensor.
  generalize hfm :
    (fst Mty.obj Nty.obj).app V ((Mty ⊗ Nty).obj.map f x) = m
  generalize hsn :
    (snd Mty.obj Nty.obj).app V ((Mty ⊗ Nty).obj.map f x) = n
  rw [hfst] at hfm
  rw [hsnd] at hsn
  rw [← hfm, ← hsn]
  have hpure :=
    (PresheafOfModulesOfCommRing.Monoidal.tensorObj_map_tmul (M₁ := M.val) (M₂ := N.val) f
      ((fst Mty.obj Nty.obj).app U x) ((snd Mty.obj Nty.obj).app U x)).symm
  erw [hpure]
  -- The sheafification unit commutes with restriction.
  have hη := PresheafOfModules.naturality_apply
    ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf S).obj)).unit.app (M.val ⊗ N.val)) f
    (((fst Mty.obj Nty.obj).app U x) ⊗ₜ[S.obj.obj U] ((snd Mty.obj Nty.obj).app U x))
  erw [hη]
  -- The inverse tensor identification commutes with restriction.
  have he := PresheafOfModules.naturality_apply (M.tensorUnderlyingIso N).inv.val f
    (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf S).obj)).unit.app (M.val ⊗ N.val)).app U
      (((fst Mty.obj Nty.obj).app U x) ⊗ₜ[S.obj.obj U] ((snd Mty.obj Nty.obj).app U x)))
  erw [he]
  rfl

end CategoryTheory.Sheaf
