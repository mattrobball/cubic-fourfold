module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.vertical_pair

public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory MonObj

namespace HodgeAtoms.Stack

universe u

/-- Commuting endomorphisms induce commuting pullbacks on coherent equivariant maps. -/
theorem precomp_comm_functor {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (B : CoherentGroupPresheafAction (yonedaGrp.obj G) F) {Q : Mod (Over S) G.X}
    (x y : Q ⟶ Q) (h : x ≫ y = y ≫ x) :
    coherentEquivariantMapsPrecomp G B y ⋙ coherentEquivariantMapsPrecomp G B x =
      coherentEquivariantMapsPrecomp G B x ⋙ coherentEquivariantMapsPrecomp G B y :=
  (precomp_comp_functor G B x y).trans
    ((congrArg (fun z : Q ⟶ Q => coherentEquivariantMapsPrecomp G B z) h).trans
      (precomp_comp_functor G B y x).symm)

end HodgeAtoms.Stack
