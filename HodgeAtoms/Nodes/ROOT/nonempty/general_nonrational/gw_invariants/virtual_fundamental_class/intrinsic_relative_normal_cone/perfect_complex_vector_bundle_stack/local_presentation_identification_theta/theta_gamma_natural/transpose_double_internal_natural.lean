module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma_generic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma_natural.pre_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma_generic.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma_natural.cochain_double_map_f

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open HomologicalComplex

namespace HodgeAtoms

/-- Naturality of `transposeDoubleArrowIso` for the internal Hom into the unit, expressed
with the precomposition arrow morphism. -/
theorem transposeDoubleArrowIsoNatural_preArrow {A : Type*} [Category A]
    [MonoidalCategory A] [MonoidalClosed A] [HasZeroMorphisms A] [HasZeroObject A]
    {a a' : Arrow A} (s : a ⟶ a') :
    preArrow (Arrow.homMk
        (f := Arrow.mk (((cochainDoubleFunctor A (-1)).obj a).d (-1) 0))
        (g := Arrow.mk (((cochainDoubleFunctor A (-1)).obj a').d (-1) 0))
        (((cochainDoubleFunctor A (-1)).map s).f (-1))
        (((cochainDoubleFunctor A (-1)).map s).f 0)
        (((cochainDoubleFunctor A (-1)).map s).comm (-1) 0)) ≫
      (transposeDoubleArrowIso ((MonoidalClosed.internalHom.flip).obj (𝟙_ A)) a).hom =
    (transposeDoubleArrowIso ((MonoidalClosed.internalHom.flip).obj (𝟙_ A)) a').hom ≫
      preArrow s := by
  let g := (cochainDoubleFunctor A (-1)).map s
  have hpre : ∀ {x y : A} (f : x ⟶ y),
      ((MonoidalClosed.internalHom.flip).obj (𝟙_ A)).map f.op =
        (MonoidalClosed.pre f).app (𝟙_ A) := fun f => rfl
  let ga : Arrow.mk (((cochainDoubleFunctor A (-1)).obj a).d (-1) 0) ⟶
      Arrow.mk (((cochainDoubleFunctor A (-1)).obj a').d (-1) 0) :=
    Arrow.homMk (g.f (-1)) (g.f 0) (g.comm (-1) 0)
  change preArrow ga ≫
      (transposeDoubleArrowIso ((MonoidalClosed.internalHom.flip).obj (𝟙_ A)) a).hom =
    (transposeDoubleArrowIso ((MonoidalClosed.internalHom.flip).obj (𝟙_ A)) a').hom ≫
      preArrow s
  apply Arrow.hom_ext
  · rw [Arrow.comp_left, Arrow.comp_left, preArrow_left, preArrow_left]
    change (MonoidalClosed.pre ga.right).app (𝟙_ A) ≫
        (transposeDoubleArrowIso ((MonoidalClosed.internalHom.flip).obj (𝟙_ A)) a).hom.left =
      (transposeDoubleArrowIso ((MonoidalClosed.internalHom.flip).obj (𝟙_ A)) a').hom.left ≫
        (MonoidalClosed.pre s.right).app (𝟙_ A)
    rw [← hpre ga.right, ← hpre s.right]
    have hgr : ga.right = g.f 0 := rfl
    rw [hgr, (transposeDoubleArrowIso_hom ((MonoidalClosed.internalHom.flip).obj (𝟙_ A)) a).1,
      (transposeDoubleArrowIso_hom ((MonoidalClosed.internalHom.flip).obj (𝟙_ A)) a').1]
    have hf1 : g.f 0 =
        (HomologicalComplex.doubleXIso₁ a.hom
          (by decide : (ComplexShape.up ℤ).Rel (-1) 0) (by decide)).hom ≫
          s.right ≫
        (HomologicalComplex.doubleXIso₁ a'.hom
          (by decide : (ComplexShape.up ℤ).Rel (-1) 0) (by decide)).inv := by
      simpa using cochainDoubleFunctor_map_f1 (-1) s
    rw [hf1]
    simp only [op_comp, Functor.map_comp, Category.assoc]
    have hcancel :
        ((MonoidalClosed.internalHom.flip).obj (𝟙_ A)).map
            (HomologicalComplex.doubleXIso₁ a.hom
              (by decide : (ComplexShape.up ℤ).Rel (-1) 0) (by decide)).hom.op ≫
          ((MonoidalClosed.internalHom.flip).obj (𝟙_ A)).map
            (HomologicalComplex.doubleXIso₁ a.hom
              (by decide : (ComplexShape.up ℤ).Rel (-1) 0) (by decide)).inv.op = 𝟙 _ := by
      rw [← Functor.map_comp, ← op_comp, Iso.inv_hom_id, CategoryTheory.op_id,
        CategoryTheory.Functor.map_id]
    rw [hcancel, Category.comp_id]
  · rw [Arrow.comp_right, Arrow.comp_right, preArrow_right, preArrow_right]
    change (MonoidalClosed.pre ga.left).app (𝟙_ A) ≫
        (transposeDoubleArrowIso ((MonoidalClosed.internalHom.flip).obj (𝟙_ A)) a).hom.right =
      (transposeDoubleArrowIso ((MonoidalClosed.internalHom.flip).obj (𝟙_ A)) a').hom.right ≫
        (MonoidalClosed.pre s.left).app (𝟙_ A)
    rw [← hpre ga.left, ← hpre s.left]
    have hgl : ga.left = g.f (-1) := rfl
    rw [hgl, (transposeDoubleArrowIso_hom ((MonoidalClosed.internalHom.flip).obj (𝟙_ A)) a).2,
      (transposeDoubleArrowIso_hom ((MonoidalClosed.internalHom.flip).obj (𝟙_ A)) a').2]
    have hf0 : g.f (-1) =
        (HomologicalComplex.doubleXIso₀ a.hom
          (by decide : (ComplexShape.up ℤ).Rel (-1) 0)).hom ≫
          s.left ≫
        (HomologicalComplex.doubleXIso₀ a'.hom
          (by decide : (ComplexShape.up ℤ).Rel (-1) 0)).inv := by
      simpa using cochainDoubleFunctor_map_f0 (-1) s
    rw [hf0]
    simp only [op_comp, Functor.map_comp, Category.assoc]
    have hcancel :
        ((MonoidalClosed.internalHom.flip).obj (𝟙_ A)).map
            (HomologicalComplex.doubleXIso₀ a.hom
              (by decide : (ComplexShape.up ℤ).Rel (-1) 0)).hom.op ≫
          ((MonoidalClosed.internalHom.flip).obj (𝟙_ A)).map
            (HomologicalComplex.doubleXIso₀ a.hom
              (by decide : (ComplexShape.up ℤ).Rel (-1) 0)).inv.op = 𝟙 _ := by
      rw [← Functor.map_comp, ← op_comp, Iso.inv_hom_id, CategoryTheory.op_id,
        CategoryTheory.Functor.map_id]
    rw [hcancel, Category.comp_id]

end HodgeAtoms
