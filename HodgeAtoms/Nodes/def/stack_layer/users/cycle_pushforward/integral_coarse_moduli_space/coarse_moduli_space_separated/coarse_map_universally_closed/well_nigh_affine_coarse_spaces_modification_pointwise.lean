module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Sites.Descent.Discrete
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo

/-! # Modifications into a discrete pseudofunctor are pointwise equalities

For strong transformations `η θ : F ⟶ Pseudofunctor.ofPresheaf Y` into the discrete pseudofunctor
of a presheaf of sets `Y`, a modification exists exactly when `η` and `θ` agree on underlying
points in every fibre: the components of a modification are morphisms in the discrete fibres of
`Pseudofunctor.ofPresheaf Y`, which exist only between objects with the same point, and the
naturality conditions are then automatic because those fibres have subsingleton homs.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w v u

attribute [local instance] CategoryTheory.uliftCategory

/-- A modification between strong transformations into a discrete pseudofunctor exists iff the
two transformations agree on underlying points in every fibre. -/
@[blueprint "well_nigh_affine_coarse_spaces_modification_pointwise"]
theorem modification_pointwise_iff {C : Type u} [Category.{v} C] {Y : Cᵒᵖ ⥤ Type w}
    {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1}}
    {η θ : F ⟶ Pseudofunctor.ofPresheaf.{w + 1} Y} :
    Nonempty (Pseudofunctor.StrongTrans.Modification η θ) ↔
      ∀ (T : C) (x : F.obj ⟨Opposite.op T⟩),
        Pseudofunctor.ofPresheaf.objEquiv.{w + 1} (Opposite.op T) ((η.app ⟨Opposite.op T⟩).toFunctor.obj x) =
          Pseudofunctor.ofPresheaf.objEquiv.{w + 1} (Opposite.op T) ((θ.app ⟨Opposite.op T⟩).toFunctor.obj x) := by
  constructor
  · rintro ⟨m⟩
    intro T x
    exact Pseudofunctor.ofPresheaf.eq_of_hom ((m.app ⟨Opposite.op T⟩).toNatTrans.app x)
  · intro h
    refine ⟨⟨?_, ?_⟩⟩
    · intro a
      obtain ⟨T⟩ := a
      obtain ⟨S⟩ := T
      refine ⟨⟨fun x => Pseudofunctor.ofPresheaf.homMk (h S x), ?_⟩⟩
      intro x y f
      exact Subsingleton.elim _ _
    · intro a b f
      obtain ⟨T⟩ := a
      obtain ⟨S⟩ := T
      obtain ⟨T'⟩ := b
      obtain ⟨S'⟩ := T'
      refine Cat.Hom₂.ext ?_
      ext z
      exact Subsingleton.elim _ _

end HodgeAtoms.Stack
