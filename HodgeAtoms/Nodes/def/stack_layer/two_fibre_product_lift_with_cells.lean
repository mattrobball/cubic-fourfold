module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The canonical lift of a cone over stacks over `B`, together with its two canonical projection
isomorphisms (whose components are identities). -/
def StackOver.twoFibreProductLiftWithCells {B : Scheme.{u}} {W X Y Z : StackOver B}
    (p : StackOver.Hom X Z) (r : StackOver.Hom Y Z)
    (f : StackOver.Hom W X) (g : StackOver.Hom W Y)
    (θ : @Iso (W.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory (F := W.X.toSchPseudofunctor)
        (G := Z.X.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp f.left p.left)
      (Pseudofunctor.StrongTrans.vcomp g.left r.left)) :
    Σ L : StackOver.Hom W (StackOver.twoFibreProduct p r),
      (@Iso (W.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor)
        (Pseudofunctor.StrongTrans.homCategory (F := W.X.toSchPseudofunctor)
          (G := X.X.toSchPseudofunctor))
        (Pseudofunctor.StrongTrans.vcomp L.left
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left r.left))
        f.left) ×
      (@Iso (W.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor)
        (Pseudofunctor.StrongTrans.homCategory (F := W.X.toSchPseudofunctor)
          (G := Y.X.toSchPseudofunctor))
        (Pseudofunctor.StrongTrans.vcomp L.left
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left r.left))
        g.left) :=
  ⟨StackOver.Hom.mk' (twoFibreProductLift.{u, u + 1} p.left r.left f.left g.left θ) (by
      intro U x
      exact (hom_eq (yoneda.obj B) ((X.toBase.app ⟨op U⟩).toFunctor.map
        (((twoFibreProductLift_fstIso.{u, u + 1} p.left r.left f.left g.left
          θ).hom.as.app ⟨op U⟩).toNatTrans.app x))).trans (f.str_app U x)),
    twoFibreProductLift_fstIso.{u, u + 1} p.left r.left f.left g.left θ,
    twoFibreProductLift_sndIso.{u, u + 1} p.left r.left f.left g.left θ⟩

/-- The first projection cell of `twoFibreProductLiftWithCells` has identity components. -/
theorem StackOver.twoFibreProductLiftWithCells_fstIso_hom_app {B : Scheme.{u}} {W X Y Z : StackOver B}
    (p : StackOver.Hom X Z) (r : StackOver.Hom Y Z)
    (f : StackOver.Hom W X) (g : StackOver.Hom W Y)
    (θ : @Iso (W.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory (F := W.X.toSchPseudofunctor)
        (G := Z.X.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp f.left p.left)
      (Pseudofunctor.StrongTrans.vcomp g.left r.left))
    (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : W.X.toSchPseudofunctor.obj b) :
    (((StackOver.twoFibreProductLiftWithCells p r f g θ).2.1.hom.as.app b).toNatTrans.app k) ≍
      𝟙 ((f.left.app b).toFunctor.obj k) :=
  heq_of_eq (twoFibreProductLift_fstIso_hom_app p.left r.left f.left g.left θ b k)

end HodgeAtoms.Stack
