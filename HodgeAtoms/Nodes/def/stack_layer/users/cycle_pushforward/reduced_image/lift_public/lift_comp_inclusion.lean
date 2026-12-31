module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u


/-- The lift of `φ` to a closed substack, followed by the inclusion, is `φ`. -/
theorem ClosedSubstack.lift_comp_inclusion {G Y : StackInGroupoids.{u}} (V : ClosedSubstack Y)
    (φ : StackInGroupoids.Hom G Y)
    (h : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : G.toSchPseudofunctor.obj T),
      V.objects.prop T ((φ.app T).toFunctor.obj w)) :
    letI : (V.objects : Y.toSchPseudofunctor.ObjectProperty).IsClosedUnderMapObj :=
      V.isClosedUnderMapObj
    Pseudofunctor.StrongTrans.vcomp (V.lift φ h)
      (Pseudofunctor.ObjectProperty.ι V.objects) = φ := by
  cases φ with | mk app nat nn ni nc =>
  simp only [ClosedSubstack.lift, IntegralSubstack.fullSubstackLift, Pseudofunctor.StrongTrans.vcomp,
    Pseudofunctor.StrongTrans.mkOfOplax, Oplax.StrongTrans.vcomp, Oplax.StrongTrans.mkOfOplax,
    Oplax.OplaxTrans.vcomp, Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax]
  congr 1
  funext a b f
  apply Iso.ext
  ext x
  simp
  erw [Category.id_comp]
  change (nat f).hom.toNatTrans.app x ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = _
  simp


end HodgeAtoms.Stack
