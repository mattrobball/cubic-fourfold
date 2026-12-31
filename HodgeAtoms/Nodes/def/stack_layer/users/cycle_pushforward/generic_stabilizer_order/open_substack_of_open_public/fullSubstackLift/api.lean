module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.open_substack_of_open_public.fullSubstackLift

/-!
# The lift to a full substack

The lift of a morphism to a full substack, followed by the inclusion, is the morphism.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- The lift of `φ : G ⟶ Y` to the full substack cut out by `P`, followed by the inclusion of that
substack, is `φ`. -/
theorem fullSubstackLift_comp_ι {G Y : StackInGroupoids.{u}}
    (P : Y.toSchPseudofunctor.ObjectProperty) [P.IsClosedUnderMapObj]
    (hStack : P.fullsubcategory.IsStack Scheme.fppfTopology)
    (φ : StackInGroupoids.Hom G Y)
    (h : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : G.toSchPseudofunctor.obj T),
      P.prop T ((φ.app T).toFunctor.obj w)) :
    Pseudofunctor.StrongTrans.vcomp (fullSubstackLift P hStack φ h) P.ι = φ := by
  cases φ with | mk app nat nn ni nc =>
  simp only [fullSubstackLift, Pseudofunctor.StrongTrans.vcomp,
    Pseudofunctor.StrongTrans.mkOfOplax, Oplax.StrongTrans.vcomp, Oplax.StrongTrans.mkOfOplax,
    Oplax.OplaxTrans.vcomp, Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax]
  congr 1
  funext a b f
  apply Iso.ext
  ext x
  simp
  change (nat f).hom.toNatTrans.app x ≫ 𝟙 _ = (nat f).hom.toNatTrans.app x
  exact Category.comp_id _

end HodgeAtoms.Stack.IntegralSubstack
