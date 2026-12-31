module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.SchemeActionLabels

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open CartesianMonoidalCategory MonoidalCategory
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Project a group-labelled point to the opposite slice over `B` in `S`-schemes, via an
invariant morphism `π : Q → B` of `S`-schemes. The map on arrows is the underlying change
of test, which is over `B` by invariance. -/
@[blueprint "action_label_invariant_projection"]
def actionLabelInvariantProjection {S : Scheme.{u}} (G : Grp (Over S))
    (Q : Mod (Over S) G.X) {B : Over S} (π : Q.X ⟶ B)
    (hπ : γ[G.X,Q.X] ≫ π = snd G.X Q.X ≫ π) :
    SchemeActionLabels G Q ⥤ (Over B)ᵒᵖ := by
  have invariant {V : Over S} (g : V ⟶ G.X) (v : V ⟶ Q.X) : (g • v) ≫ π = v ≫ π := by
    change (lift g v ≫ γ[G.X,Q.X]) ≫ π = _
    rw [Category.assoc, hπ, ← Category.assoc, lift_snd]
  refine { obj := fun x => op (Over.mk (x.fiber.down.as ≫ π))
           map := fun {x y} f => (Over.homMk f.base.base.unop ?_).op
           map_id := ?_, map_comp := ?_ }
  · let g : y.base.base.unop ⟶ G.X := f.base.fiber
    have point : g • (f.base.base.unop ≫ x.fiber.down.as) = y.fiber.down.as := Discrete.eq_of_hom f.fiber
    change f.base.base.unop ≫ x.fiber.down.as ≫ π = y.fiber.down.as ≫ π
    rw [← point, invariant, Category.assoc]
  · intro x
    apply Quiver.Hom.unop_inj
    exact Over.OverMorphism.ext rfl
  · intro x y z f g
    apply Quiver.Hom.unop_inj
    exact Over.OverMorphism.ext rfl

end HodgeAtoms.Stack
