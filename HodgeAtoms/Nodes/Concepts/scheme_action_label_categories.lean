module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.schemeActionLabelsMap

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- The categories of group-labelled scheme points vary functorially in the
scheme with action, by the original equivariant maps on points. -/
@[blueprint "scheme_action_label_categories"]
def schemeActionLabelCategories {S : Scheme.{u}} (G : Grp (Over S)) :
    Mod (Over S) G.X ⥤ Cat.{u,u+1} where
  obj Q := Cat.of (SchemeActionLabels G Q)
  map f := (schemeActionLabelsMap G f).toCatHom
  map_id Q := by
    have h : schemeActionPointsMap G (𝟙 Q) = 𝟙 (schemeActionPoints G Q.X) := by
      apply NatTrans.ext
      funext U
      apply ConcreteCategory.hom_ext
      intro s
      exact Category.comp_id s
    apply Cat.Hom.ext
    change Grothendieck.map (Functor.whiskerRight (schemeActionPointsMap G (𝟙 Q)) _) = 𝟭 _
    rw [h, Functor.whiskerRight_id', Grothendieck.map_id_eq]
  map_comp {Q R T} f g := by
    have h : schemeActionPointsMap G (f ≫ g) = schemeActionPointsMap G f ≫
        schemeActionPointsMap G g := by
      apply NatTrans.ext
      funext U
      apply ConcreteCategory.hom_ext
      intro s
      exact (Category.assoc s f.hom g.hom).symm
    apply Cat.Hom.ext
    change Grothendieck.map (Functor.whiskerRight (schemeActionPointsMap G (f ≫ g)) _) =
      schemeActionLabelsMap G f ⋙ schemeActionLabelsMap G g
    rw [h, Functor.whiskerRight_comp, Grothendieck.map_comp_eq]
    rfl

end HodgeAtoms.Stack
