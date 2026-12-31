module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Cancel the comparison out of the product quotient. Both quotient
presentations are equivalences, so the comparison between them is one too. -/
theorem equivariantChowInducedTest_cancel {P W M X : SchPseudofunctor.{u}}
    (q : P ⟶ M) (e : W ⟶ M) (k : P ⟶ W) (f : M ⟶ X) (g : W ⟶ X)
    (hq : ∀ U : Scheme.{u}ᵒᵖ, (q.app ⟨U⟩).toFunctor.IsEquivalence)
    (he : ∀ U : Scheme.{u}ᵒᵖ, (e.app ⟨U⟩).toFunctor.IsEquivalence)
    (hk : k ≫ e ≅ q) (h : k ≫ g ≅ q ≫ f) :
    Nonempty (e ≫ f ≅ g) := by
  have eqv : ∀ a, (k.app a).toFunctor.IsEquivalence := by
    rintro ⟨U⟩
    have i : (k.app ⟨U⟩).toFunctor ⋙ (e.app ⟨U⟩).toFunctor ≅ (q.app ⟨U⟩).toFunctor :=
      Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hk ⟨U⟩)
    have := Functor.isEquivalence_of_iso i.symm
    exact Functor.isEquivalence_of_comp_right _ (e.app ⟨U⟩).toFunctor
  let E := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence k
  let c : E.inv ≫ k ≅ 𝟙 W := E.counit
  let t := (α_ k e f).symm ≪≫ Bicategory.whiskerRightIso hk f ≪≫ h.symm
  exact ⟨(λ_ (e ≫ f)).symm ≪≫ Bicategory.whiskerRightIso c.symm _ ≪≫
    α_ E.inv k _ ≪≫ Bicategory.whiskerLeftIso E.inv t ≪≫
    (α_ E.inv k g).symm ≪≫ Bicategory.whiskerRightIso c _ ≪≫ λ_ g⟩

end HodgeAtoms.Stack
