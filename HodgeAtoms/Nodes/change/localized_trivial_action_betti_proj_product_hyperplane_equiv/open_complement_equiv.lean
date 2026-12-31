module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.common_open_bundle.open_complement_fibre
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.def.stack_layer.scheme_stack

/-! # The open complement of the hyperplane, as a stack over a variable base

The open complement of a closed substack whose test objects avoid it exactly over an open of the
second scheme is, fibre by fibre, equivalent to the 2-fibre product of `π` with the open's map
to the base.  This is the two-fibre-product form of the open-complement equivalence: the
codomain stack is the stack 2-fibre product `twoFibreProductStack`, so the equivalence is between
stacks in groupoids, compatibly with the projections to the first factor.
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Let `E` be the 2-fibre product of `f : A ⟶ h_B` and a scheme map `r : E' ⟶ B`, let `Z₀` be a
closed substack of `E`, and let `Ω` be an open of `E'` such that an object of `E` avoids `Z₀`
exactly when its image in `E'` lies in `Ω`.  Then the open complement of `Z₀` is fibrewise
equivalent to the stack 2-fibre product of `f` and `Ω ⟶ B`, compatibly with the projections
to `A`. -/
theorem exists_openComplement_hyperplane_equiv_XΩ
    {S : Scheme.{u}} (E : StackOver S)
    (Z₀ : ClosedSubstack E.X) {B E' : Scheme.{u}} {A : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom A (schemeStack B)) (r : E' ⟶ B)
    (p : E.X.toSchPseudofunctor ⟶ A.toSchPseudofunctor)
    (τ : E.X.toSchPseudofunctor ⟶ (schemeStack E').toSchPseudofunctor)
    (θ : p ≫ f ≅ τ ≫ schemeStackMap r)
    (hL : ∀ X, ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f (schemeStackMap r) p τ θ).app
      X).toFunctor.IsEquivalence)
    (Ω : E'.Opens)
    (hΩ : ∀ (T : Scheme.{u}) (y : E.X.toSchPseudofunctor.obj ⟨op T⟩),
      (Z₀.openComplementObjects E.X).prop ⟨op T⟩ y ↔
        Set.range ((τ.app ⟨op T⟩).toFunctor.obj y).down.as.base ⊆ (Ω : Set E')) :
    ∃ G : StackInGroupoids.Hom (Z₀.openComplement E).1.X
        (twoFibreProductStack f (schemeStackMap (Ω.ι ≫ r))),
      (∀ X, (G.app X).toFunctor.IsEquivalence) ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (Z₀.openComplement E).1.X.toSchPseudofunctor) (G := A.toSchPseudofunctor))
        (G.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          f (schemeStackMap (Ω.ι ≫ r))))
        ((Z₀.openComplement E).2.left.vcomp p)) := by
  obtain ⟨G, hG, hGiso⟩ := exists_openComplement_overEquiv E Z₀ f r p τ θ hL Ω hΩ
  exact ⟨G, hG, hGiso⟩

end HodgeAtoms.Stack
