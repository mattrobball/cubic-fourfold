module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_standard_pair_geometry.torus_points
import all HodgeAtoms.Nodes.«def».chow.edidin_graham_standard_pair_geometry.torus_points

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti TauCeti.DiagonalizableGroup

universe u

namespace HodgeAtoms.Stack

variable {K : Type u} [CommRing K]

/-- The ring map defined by a point sends `x` to the value at `x` of the points ring
equivalence at that point. -/
theorem pointsHom_hom_apply (G : FGCommGrpCat.{u}) {T : Over (Spec (CommRingCat.of K))}
    (p : T ⟶ (DiagonalizableGroup.groupScheme K G).X) (x : MonoidAlgebra K G) :
    (torusPointsHom G p).hom x = (groupSchemePointsAlgΓMulEquiv G T p).ofConv x := by rfl

end HodgeAtoms.Stack
