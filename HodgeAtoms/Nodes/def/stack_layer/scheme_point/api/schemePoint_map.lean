module

public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
import all HodgeAtoms.Nodes.«def».stack_layer.scheme_point
public import HodgeAtoms.Nodes.«def».stack_layer.points.map

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- A scheme morphism sends scheme points to scheme points. -/
theorem schemePoint_map {U Y : Scheme.{u}} (v : U ⟶ Y) (z : U) :
    Points.map (yoneda.map v) (schemePoint U z) = schemePoint Y (v z) := by
  simp only [schemePoint, Points.map_mk]
  apply Points.sound
  refine ⟨Spec (U.residueField z),
    ⟨U.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩,
    𝟙 _, Spec.map (v.residueFieldMap z), ?_⟩
  simpa using (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField v z).symm

end HodgeAtoms.Stack
