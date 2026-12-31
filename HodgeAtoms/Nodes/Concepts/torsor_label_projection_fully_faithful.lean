module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.action_label_invariant_projection
public import HodgeAtoms.Nodes.Concepts.fppf_torsor_section_translator

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Between two points of a torsor every base test arrow has one lift
in the labelled point category. Its group coordinate is the inverse shear. -/
@[blueprint "torsor_label_projection_fully_faithful"]
def torsorLabelProjectionFullyFaithful {S : Scheme.{u}} (G : Grp (Over S))
    (Q : Mod (Over S) G.X) {B : Over S} (π : Q.X ⟶ B) [t : IsFppfGTorsor (G := G.X) π] :
    (actionLabelInvariantProjection G Q π t.actOver).FullyFaithful := by
  let P := actionLabelInvariantProjection G Q π t.actOver
  let τ {x y : SchemeActionLabels G Q} (f : P.obj x ⟶ P.obj y) :=
    fppfTorsorSectionTranslator (G := G.X) π (f.unop.left ≫ x.fiber.down.as) y.fiber.down.as
      ((Category.assoc _ _ _).trans (Over.w f.unop))
  let lift {x y : SchemeActionLabels G Q} (f : P.obj x ⟶ P.obj y) : x ⟶ y :=
    ⟨⟨f.unop.left.op, (τ f).val⟩, Discrete.eqToHom (by
      change (τ f).val • (f.unop.left ≫ x.fiber.down.as) = y.fiber.down.as
      exact (τ f).property.1)⟩
  refine { preimage := lift, map_preimage := ?_, preimage_map := ?_ }
  · intro x y f
    apply Quiver.Hom.unop_inj
    exact Over.OverMorphism.ext rfl
  · intro x y f
    refine Grothendieck.ext _ _ ?_ Discrete.hom_eq
    refine Grothendieck.ext _ _ rfl ?_
    rw [eqToHom_refl, Category.id_comp]
    let g : y.base.base.unop ⟶ G.X := f.base.fiber
    have hg : g • (f.base.base.unop ≫ x.fiber.down.as) = y.fiber.down.as := Discrete.eq_of_hom f.fiber
    exact ((τ (P.map f)).property.2 g hg).symm

end HodgeAtoms.Stack
