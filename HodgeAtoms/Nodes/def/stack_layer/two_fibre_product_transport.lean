module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- If the projection `X ×_Z Y → X` is a fibrewise equivalence, invert it and
compose with the second projection to obtain the transport `X → Y` over `S`. -/
@[blueprint "two_fibre_product_transport"]
def StackOver.twoFibreProductTransport {S : Scheme.{u}} {X Y Z : StackOver S}
    (p : StackOver.Hom X Z) (q : StackOver.Hom Y Z)
    (h : ∀ T, ((StackOver.twoFibreProductFst p q).left.app T).toFunctor.IsEquivalence) :
    StackOver.Hom X Y := by
  let fst := StackOver.twoFibreProductFst p q
  let snd := StackOver.twoFibreProductSnd p q
  letI (T : LocallyDiscrete (Scheme.{u}ᵒᵖ)) : (fst.left.app T).toFunctor.IsEquivalence :=
    h T
  let e := fst.left.equivalenceOfIsEquivalence
  refine StackOver.Hom.mk' (e.inv ≫ snd.left) ?_
  intro T x
  let b : LocallyDiscrete (Scheme.{u}ᵒᵖ) := ⟨op T⟩
  let y := (e.inv.app b).toFunctor.obj x
  have hc : X.str ((fst.left.app b).toFunctor.obj y) = X.str x :=
    hom_eq (yoneda.obj S)
      ((X.toBase.app b).toFunctor.map
        ((Pseudofunctor.StrongTrans.isoApp e.counit b).hom.toNatTrans.app x))
  exact (snd.str_app T y).trans ((fst.str_app T y).symm.trans hc)

end HodgeAtoms.Stack
