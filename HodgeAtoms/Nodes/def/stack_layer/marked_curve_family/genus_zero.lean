module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero

/-!
# Genus zero of a marked prestable curve family

A marked curve family with algebraic-space total space (`Stack.MarkedCurveFamily`) has genus
zero when every TauCeti pointed prestable family it restricts to over an etale scheme has genus
zero (`Stack.GenusZero`). "Every" makes the notion independent of a choice of cover.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms

namespace Stack

universe u

/-- A marked curve family `F` over `T` has genus zero when, for every etale morphism of schemes
`f : V ⟶ T`, every TauCeti pointed prestable family `P` over `V` and every isomorphism over `V`
from the pullback of `F.space` along `f` to the total space of `P` that takes the pulled-back
markings to the markings of `P`, the structure map of `P` has genus zero. -/
@[blueprint "def.stack_layer.marked_curve_family.genus_zero"]
def MarkedCurveFamily.GenusZero {T : Scheme.{u}} {n : ℕ} (F : MarkedCurveFamily T n) : Prop :=
  ∀ (V : Scheme.{u}) (f : V ⟶ T), Etale f →
    ∀ (P : PointedPrestableFamily V n)
      (e : pullback F.space.hom.hom (yoneda.map f) ≅ yoneda.obj P.total),
      e.hom ≫ yoneda.map P.toBase = pullback.snd _ _ →
      (∀ j, yoneda.map (P.marking j) ≫ e.inv ≫ pullback.fst _ _ =
        yoneda.map f ≫ (F.marking j).hom) →
      Stack.GenusZero P.toBase

end Stack

end HodgeAtoms
