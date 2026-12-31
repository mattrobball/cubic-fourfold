module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.quotient_stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory Opposite
open scoped MonObj

namespace HodgeAtoms.Stack

open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

universe u

variable {S : Scheme.{u}}


local notation "Point" => Over.mk (𝟙 S)
local notation "BG" G => quotientStackOver G Point
local notation "hB" q => StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map q))


/-- The mixed quotient of a stack with a `G`-action encoded by its quotient over `BG`,
formed using a specified `G`-torsor on the base scheme. -/
@[blueprint "edidin_graham_mixed_quotient"]
def edidinGrahamMixedQuotient {G : Over S} [GrpObj G]
    [IsAffineHom G.hom] (B : Over S) {Q : StackOver S}
    (actionQuotient : StackOver.Hom Q (BG G))
    (torsor : QuotientStackObj G Point B)
    (classifying : StackOver.Hom (hB B.hom) (BG G))
    (_classifies : Nonempty
      ((classifying.left.app ⟨op B.left⟩).toFunctor.obj ⟨⟨𝟙 B.left⟩⟩ ≅
        (show (BG G).X.toSchPseudofunctor.obj ⟨op B.left⟩ from
          SliceExtension.mk B.hom torsor))) :
    StackOver S :=
  StackOver.twoFibreProduct actionQuotient classifying

end HodgeAtoms.Stack
