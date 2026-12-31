module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_etale_global_sections.implementation

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section EtaleRestriction

variable {Y : StackInGroupoids.{u}}

/-! ### Part 1: Small étale restriction of a Cartesian finite locally free module -/

/-- The morphism in the big site of `Y` induced by a morphism `f : W ⟶ U` in `Y_et` at a
scheme point `j` of `W`. -/
def etaleSiteHomToCoGroth {W U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
    (f : W ⟶ U) (j : W.V.obj.Elements) :
    etaleElemToCoGroth W j ⟶ etaleElemToCoGroth U ((NatTrans.mapElements f.φ.hom).obj j) where
  base := 𝟙 j.1.unop
  fiber := (f.α j.1 j.2).hom ≫
    (Y.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app _

end EtaleRestriction

end HodgeAtoms.Stack
