module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_action_diagram_data

public noncomputable section

universe w v u v₁ u₁

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

section ScalarActionAssoc

variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ RingCat.{w})
  (P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v₁, u₁}) (D : ScalarAction O P)

/-- Associativity coherence for the abstract scalar diagram transitions. -/
theorem scalarActionDiagram_assoc {X Y Z W : scalarActionGroth O}
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) :
    (Cat.Hom.isoMk (scalarActionTcomp O P D (f ≫ g) h)).hom ≫
      Bicategory.whiskerRight (Cat.Hom.isoMk (scalarActionTcomp O P D f g)).hom
        (scalarActionT O P D h).toCatHom ≫
      (Bicategory.associator (scalarActionT O P D f).toCatHom
        (scalarActionT O P D g).toCatHom (scalarActionT O P D h).toCatHom).hom ≫
      Bicategory.whiskerLeft (scalarActionT O P D f).toCatHom
        (Cat.Hom.isoMk (scalarActionTcomp O P D g h)).inv ≫
      (Cat.Hom.isoMk (scalarActionTcomp O P D f (g ≫ h))).inv = eqToHom (by simp) := by
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext x
  simp only [scalarActionTcomp_hom_app, scalarActionTcomp_inv_app, cat_isoMk_hom_app',
    cat_isoMk_inv_app', Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.whiskerLeft_app,
    Cat.associator_hom_app, Cat.eqToHom_app, scalarActionT, Functor.comp_obj,
    Functor.toCatHom_toFunctor, Functor.comp_map, Category.assoc]
  erw [Functor.comp_map]
  exact scalarAction_assoc_chase O P D f.base.unop g.base.unop h.base.unop _ _ _ x _ _ _ _
    (scalarAction_fiber_comp O f g) (scalarAction_fiber_comp O g h)
    (scalarAction_fiber_comp O (f ≫ g) h) (scalarAction_fiber_comp O f (g ≫ h)) rfl
    (congrArg₂ (fun (a : O.obj (op W.base.unop)) (b : W.base.unop ⟶ X.base.unop) =>
      (D.scal W.base.unop a).obj ((scalarActionRestr P b).obj x))
      (by rw [scalarAction_fiber_comp O (f ≫ g) h, scalarAction_fiber_comp O f (g ≫ h),
        scalarAction_fiber_comp O g h, scalarAction_fiber_comp O f g, map_mul, mul_assoc,
        ← O.map_comp_apply g.base h.base f.fiber]; rfl)
      (Category.assoc _ _ _).symm)

end ScalarActionAssoc

end HodgeAtoms.Stack
