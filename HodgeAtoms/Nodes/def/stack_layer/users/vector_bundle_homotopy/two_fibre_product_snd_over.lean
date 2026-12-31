module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt

/-!
# The second projection of a 2-fibre product over a base

For stacks `X`, `Y`, `Z` over a scheme `B` and morphisms `f : X ⟶ Y`, `g : Z ⟶ Y` over `B`, the
second projection `X ×_Y Z ⟶ Z` is a morphism of stacks over `B`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The second projection `X ×_Y Z ⟶ Z` of the 2-fibre product over `B` of morphisms
`f : X ⟶ Y`, `g : Z ⟶ Y` over `B`, as a morphism over `B`: an object `(x, z, e : f x ≅ g z)` goes
to `z`, whose structure map is that of `g z`, hence (through `e`) that of `f x`, hence that of
`x`. -/
@[blueprint "def.stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over"]
def StackOver.twoFibreProductSnd {B : Scheme.{u}} {X Y Z : StackOver B} (f : StackOver.Hom X Y)
    (g : StackOver.Hom Z Y) : StackOver.Hom (StackOver.twoFibreProduct f g) Z :=
  CategoryTheory.Over.homMk
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (CategoryTheory.Over.Hom.left f)
      (CategoryTheory.Over.Hom.left g))
    (by
      apply strongTrans_eq_of_pt
      intro T x
      have e := hom_eq (yoneda.obj B) ((Y.toBase.app (.mk (Opposite.op T))).toFunctor.map x.iso.hom)
      change Z.str x.snd = X.str x.fst
      rw [← g.str_app T x.snd, ← f.str_app T x.fst]
      exact e.symm)

end HodgeAtoms.Stack
