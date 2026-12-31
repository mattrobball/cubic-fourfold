module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.Sites.Grothendieck
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.AlgebraicGeometry.Stack.Basic

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w₁ w₂ j

/-- For a prestack on a site, two morphisms of a fibre that agree after restriction along every
member of a covering family are equal. -/
@[blueprint "local_smallness_homs_cover_injective"]
theorem hom_ext_of_cover
    {C : Type u} [Category.{v} C]
    (E : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w₁, w₂})
    (J : GrothendieckTopology C)
    (hpre : E.IsPrestack J)
    {S : C} {K : Type j} (U : K → C) (f : ∀ k, U k ⟶ S)
    (hcover : Sieve.ofArrows U f ∈ J S)
    {x y : (E.obj ⟨op S⟩)} (φ ψ : x ⟶ y)
    (h : ∀ k, ((E.map (f k).op.toLoc).toFunctor.map φ) =
      ((E.map (f k).op.toLoc).toFunctor.map ψ)) :
    φ = ψ := by
  letI : E.IsPrestack J := hpre
  have hR : E.IsPrestackFor (Presieve.ofArrows U f) :=
    (E.IsPrestackFor_generate_iff (Presieve.ofArrows U f)).1
      (E.isPrestackFor' (Sieve.ofArrows U f) hcover)
  apply Pseudofunctor.IsPrestackFor.hom_ext hR
  rintro _ _ ⟨k⟩
  exact h k

end HodgeAtoms.Stack
