module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt

/-! # The two modifications force pointwise agreement on the image of `w`

Under the hypotheses of `well_nigh_affine_coarse_among_spaces_unique`, the modifications
relating `w` followed by `d₁` and by `d₂` to `h` say, fibre by fibre, that the point of the
algebraic space `A` attached by `h` to an object of `W` equals both `d₁` and `d₂` applied to
the point of `U` attached by `w`.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The pointwise content of the two modifications in the uniqueness statement: on every object
of `W` over a scheme `T`, the point `h(x)` of `A` equals `d₁(w(x))` and `d₂(w(x))`. -/
@[blueprint "well_nigh_affine_coarse_spaces_unique_pointwise"]
theorem wellNighAffine_coarse_spaces_unique_pointwise (W : StackInGroupoids.{u})
    (U : Scheme.{u}) (w : StackInGroupoids.Hom W (schemeStack U))
    (A : AlgSpace.{u}) (h : StackInGroupoids.Hom W (ofAlgSpace A))
    (d₁ d₂ : AlgSpace.ofScheme.obj U ⟶ A)
    (hd₁ : Nonempty (Pseudofunctor.StrongTrans.Modification
      (w.vcomp (HodgeAtoms.Stack.ofPresheafHom d₁.hom)) h))
    (hd₂ : Nonempty (Pseudofunctor.StrongTrans.Modification
      (w.vcomp (HodgeAtoms.Stack.ofPresheafHom d₂.hom)) h)) :
    ∀ (T : Scheme.{u}) (x : W.toSchPseudofunctor.obj ⟨Opposite.op T⟩),
      pt A.obj ((h.app ⟨Opposite.op T⟩).toFunctor.obj x) =
        d₁.hom.app (Opposite.op T)
          (pt (yoneda.obj U) ((w.app ⟨Opposite.op T⟩).toFunctor.obj x)) ∧
      pt A.obj ((h.app ⟨Opposite.op T⟩).toFunctor.obj x) =
        d₂.hom.app (Opposite.op T)
          (pt (yoneda.obj U) ((w.app ⟨Opposite.op T⟩).toFunctor.obj x)) := by
  obtain ⟨m₁⟩ := hd₁
  obtain ⟨m₂⟩ := hd₂
  intro T x
  constructor
  · have heq := hom_eq (AlgSpace.toPresheaf.obj A) ((m₁.app ⟨Opposite.op T⟩).toNatTrans.app x)
    have hpt1 : pt (AlgSpace.toPresheaf.obj A) (((w.vcomp (HodgeAtoms.Stack.ofPresheafHom d₁.hom)).app ⟨Opposite.op T⟩).toFunctor.obj x) =
        d₁.hom.app (Opposite.op T) (pt (yoneda.obj U) ((w.app ⟨Opposite.op T⟩).toFunctor.obj x)) := rfl
    rw [hpt1] at heq
    exact heq.symm
  · have heq := hom_eq (AlgSpace.toPresheaf.obj A) ((m₂.app ⟨Opposite.op T⟩).toNatTrans.app x)
    have hpt2 : pt (AlgSpace.toPresheaf.obj A) (((w.vcomp (HodgeAtoms.Stack.ofPresheafHom d₂.hom)).app ⟨Opposite.op T⟩).toFunctor.obj x) =
        d₂.hom.app (Opposite.op T) (pt (yoneda.obj U) ((w.app ⟨Opposite.op T⟩).toFunctor.obj x)) := rfl
    rw [hpt2] at heq
    exact heq.symm

end HodgeAtoms.Stack
