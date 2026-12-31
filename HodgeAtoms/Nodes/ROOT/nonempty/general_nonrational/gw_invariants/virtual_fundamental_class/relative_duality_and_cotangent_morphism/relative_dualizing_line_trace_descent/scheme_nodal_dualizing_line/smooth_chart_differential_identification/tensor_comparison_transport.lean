module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.affine_contraction_bridge
public section
open CategoryTheory
open scoped MonoidalCategory
universe u v u' v'
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false in
@[blueprint "HodgeAtoms.tensor_unconjugate"]
theorem tensor_unconjugate {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {A B E A' B' E' P : C} (eA : A ≅ A') (eB : B ≅ B') (eE : E ≅ E')
    (μ : A' ⊗ B' ≅ P) (w : A ⊗ B ⟶ E) (t : P ⟶ E')
    (h : t = μ.inv ≫ (eA.inv ⊗ₘ eB.inv) ≫ w ≫ eE.hom) :
    w ≫ eE.hom = (eA.hom ⊗ₘ eB.hom) ≫ μ.hom ≫ t := by
  rw [h]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]
  simp only [Iso.hom_inv_id, MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight,
    Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
@[blueprint "HodgeAtoms.tensor_square_change_basis"]
theorem tensor_square_change_basis {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal]
    {A B E : D} {M N P M' N' P' : C}
    (a : A ≅ F.obj M) (b : B ≅ F.obj N) (c : E ≅ F.obj P)
    (eM : M ≅ M') (eN : N ≅ N') (eP : P ≅ P')
    (w : A ⊗ B ⟶ E) (t : M ⊗ N ⟶ P)
    (h : w ≫ c.hom = (a.hom ⊗ₘ b.hom) ≫ (Functor.Monoidal.μIso F M N).hom ≫ F.map t) :
    w ≫ (c ≪≫ F.mapIso eP).hom =
      ((a ≪≫ F.mapIso eM).hom ⊗ₘ (b ≪≫ F.mapIso eN).hom) ≫
        (Functor.Monoidal.μIso F M' N').hom ≫
        F.map ((eM.inv ⊗ₘ eN.inv) ≫ t ≫ eP.hom) := by
  simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc]
  rw [← Category.assoc w c.hom, h]
  simp only [Category.assoc]
  rw [← MonoidalCategory.tensorHom_comp_tensorHom]
  simp only [Category.assoc, Functor.Monoidal.μIso_hom]
  rw [Functor.LaxMonoidal.μ_natural_assoc]
  simp only [Category.assoc, ← Functor.map_comp, ← MonoidalCategory.tensorHom_comp_tensorHom,
    Iso.hom_inv_id, MonoidalCategory.tensorHom_id, Category.id_comp]
  simp only [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, Iso.hom_inv_id,
    MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight, Category.id_comp]
end HodgeAtoms
