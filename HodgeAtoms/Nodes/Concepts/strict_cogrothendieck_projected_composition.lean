module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.strict_cat_functor_pseudofunctor_constraints
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

public section

open CategoryTheory Opposite
open scoped Bicategory

namespace HodgeAtoms

universe v₁ u₁ v₂ u₂ v₃ u₃

set_option backward.isDefEq.respectTransparency false

/-- Projection from a strict fibre of a contravariant Grothendieck construction
sends the composite fibre map to the two fibre maps followed by functor-law transport. -/
@[blueprint "strict_cogrothendieck_projected_composition"]
theorem strictCoGrothendieckProjectedComposition {C : Type u₁} [Category.{v₁} C]
    (J : Cᵒᵖ ⥤ Cat.{v₂,u₂}) :
    let P := J.toPseudofunctor.comp (𝟭 Cat.{v₂,u₂}).toPseudofunctor'
    ∀ {x y z : P.CoGrothendieck} (m : x ⟶ y) (n : y ⟶ z)
      {D : Type u₃} [Category.{v₃} D] (e : J.obj (op x.base) ⥤ D),
      e.map (Pseudofunctor.CoGrothendieck.Hom.fiber (m ≫ n)) =
        e.map m.fiber ≫ e.map ((J.map m.base.op).toFunctor.map n.fiber) ≫
        eqToHom (congrArg (fun a : J.obj (op z.base) ⟶ J.obj (op x.base) =>
          e.obj (a.toFunctor.obj z.fiber)) (J.map_comp n.base.op m.base.op).symm) := by
  intro P x y z m n D inst e
  change e.map (m.fiber ≫ (P.map m.base.op.toLoc).toFunctor.map n.fiber ≫
    (P.mapComp n.base.op.toLoc m.base.op.toLoc).inv.toNatTrans.app z.fiber) = _
  rw [(strictCatFunctorPseudofunctorConstraints J).2 n.base.op m.base.op]
  let a := (J.map m.base.op).toFunctor.map n.fiber
  let h := (J.map_comp n.base.op m.base.op).symm
  change e.map (m.fiber ≫ a ≫ (eqToHom h).toNatTrans.app z.fiber) = _
  rw [e.map_comp, e.map_comp, Cat.eqToHom_app, eqToHom_map]

end HodgeAtoms
