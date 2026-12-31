module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The 2-isomorphism from the transport followed by `q` to `p`, obtained from
pullback commutativity and the counit of the first projection equivalence. -/
@[blueprint "two_fibre_product_transport_composite"]
def StackOver.twoFibreProductTransportCompIso {S : Scheme.{u}} {X Y Z : StackOver S}
    (p : StackOver.Hom X Z) (q : StackOver.Hom Y Z)
    (h : ∀ T, ((StackOver.twoFibreProductFst p q).left.app T).toFunctor.IsEquivalence) :
    ((StackOver.twoFibreProductTransport p q h).left ≫ q.left :
      X.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor) ≅ p.left := by
  let fst := StackOver.twoFibreProductFst p q
  let snd := StackOver.twoFibreProductSnd p q
  letI (T : LocallyDiscrete (Scheme.{u}ᵒᵖ)) : (fst.left.app T).toFunctor.IsEquivalence :=
    h T
  let e := fst.left.equivalenceOfIsEquivalence
  have comm : (snd.left ≫ q.left :
      (StackOver.twoFibreProduct p q).X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor) ≅
      fst.left ≫ p.left := (twoFibreProductComm.{u, u + 1} p.left q.left).symm
  change ((e.inv ≫ snd.left) ≫ q.left :
    X.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor) ≅ p.left
  let unitIso := leftUnitor (a := X.X.toSchPseudofunctor) (b := Z.X.toSchPseudofunctor) p.left
  exact (α_ e.inv snd.left q.left) ≪≫ whiskerLeftIso e.inv comm ≪≫
    (α_ e.inv fst.left p.left).symm ≪≫ whiskerRightIso e.counit p.left ≪≫ unitIso

end HodgeAtoms.Stack
