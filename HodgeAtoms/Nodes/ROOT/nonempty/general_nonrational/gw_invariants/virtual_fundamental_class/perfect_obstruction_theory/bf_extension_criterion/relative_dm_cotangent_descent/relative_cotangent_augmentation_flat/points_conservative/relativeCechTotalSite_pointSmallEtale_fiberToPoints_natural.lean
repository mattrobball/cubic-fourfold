module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public import HodgeAtoms.Nodes.def.stack_layer.spec_of_field.api
public import HodgeAtoms.Nodes.def.stack_layer.points.map

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The geometric point on a scheme étale neighborhood maps naturally to its underlying chart
point. -/
@[blueprint "relativeCechTotalSite_pointSmallEtale_fiberToPoints_natural"]
theorem relativeCechTotalSite_pointSmallEtale_fiberToPoints_natural
    (T : AlgebraicGeometry.Scheme.{u}) (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    (s : Spec (CommRingCat.of Ω) ⟶ T) :
    let q := AlgebraicGeometry.Scheme.pointSmallEtale s
    ∀ {Z Z' : T.Etale} (g : Z ⟶ Z') (x : q.fiber.obj Z),
      Points.map (AlgSpace.ofScheme.map g.left).hom
        (Points.mk ⟨Spec (CommRingCat.of Ω),
          IsSpecOfField.ofSpec _ (Field.toIsField Ω),
          x.left⟩) =
      Points.mk ⟨Spec (CommRingCat.of Ω),
        IsSpecOfField.ofSpec _ (Field.toIsField Ω),
        (q.fiber.map g x).left⟩ := by
  intro q Z Z' g x
  rw [Points.map_mk]
  congr 1

end HodgeAtoms.Stack
