module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.torsor_label_projection_fully_faithful
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Every group-labelled point of a pointed torsor receives a unique
arrow from its section, with the lift computed by inverse shear. -/
@[blueprint "torsor_section_is_initial_labelled_point"]
def torsorSectionIsInitialLabelledPoint {S : Scheme.{u}} (G : Grp (Over S))
    (Q : Mod (Over S) G.X) {B : Over S} (π : Q.X ⟶ B) [t : IsFppfGTorsor (G := G.X) π]
    (s : B ⟶ Q.X) (hs : s ≫ π = 𝟙 B) :
    let o : SchemeActionLabels G Q := ⟨(yonedaGrp.obj G).singleObjSection.toFunctor.obj (op B), ⟨⟨s⟩⟩⟩
    IsInitial o := by
  intro o
  let P := actionLabelInvariantProjection G Q π t.actOver
  let ff := torsorLabelProjectionFullyFaithful G Q π
  let down (x : SchemeActionLabels G Q) : P.obj o ⟶ P.obj x :=
    (Over.homMk (x.fiber.down.as ≫ π) (by
      change (x.fiber.down.as ≫ π) ≫ (s ≫ π) = x.fiber.down.as ≫ π
      rw [hs, Category.comp_id])).op
  apply IsInitial.ofUniqueHom (fun x => ff.preimage (down x))
  intro x f
  apply ff.map_injective
  rw [ff.map_preimage]
  apply Quiver.Hom.unop_inj
  apply Over.OverMorphism.ext
  have w := Over.w (P.map f).unop
  change (P.map f).unop.left ≫ (s ≫ π) = x.fiber.down.as ≫ π at w
  rw [hs] at w
  change (P.map f).unop.left = x.fiber.down.as ≫ π
  exact (Category.comp_id _).symm.trans w

end HodgeAtoms.Stack
