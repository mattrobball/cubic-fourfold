module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_components_iso

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The first projection of a 2-fibre product of stacks in groupoids is
stabilizer-preserving when the second morphism of the cospan is: an automorphism of
the first component lifts, after adjustment of the second component by bijectivity on
automorphisms, to an automorphism of the pair, and an automorphism of the pair is
determined by its first component. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.two_fibre_product_fst_stabilizer_preserving"]
theorem twoFibreProduct_fst_isStabilizerPreserving {X Y Z : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X Z) (g : StackInGroupoids.Hom Y Z)
    (hg : IsStabilizerPreserving g) :
    IsStabilizerPreserving (X := twoFibreProductStack f g) (Y := X)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g) := by
  apply (isStabilizerPreserving_iff _).mpr
  intro T x
  have hgaut : Function.Bijective
      (fun (γ : ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g).app ⟨op T⟩).toFunctor.obj x ⟶
          ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g).app ⟨op T⟩).toFunctor.obj x) =>
        (g.app ⟨op T⟩).toFunctor.map γ) :=
    (isStabilizerPreserving_iff g).mp hg T _
  constructor
  · intro α α' hα
    have hfst : α.fst = α'.fst := hα
    have hsndmap : (g.app ⟨op T⟩).toFunctor.map α.snd =
        (g.app ⟨op T⟩).toFunctor.map α'.snd := by
      apply (CategoryTheory.cancel_epi x.iso.hom).mp
      rw [← α.w, ← α'.w, hfst]
    have hsnd : α.snd = α'.snd := hgaut.1 hsndmap
    exact CategoricalPullback.hom_ext hfst hsnd
  · intro β
    haveI : IsIso β := by
      have := X.isGroupoid T
      infer_instance
    obtain ⟨e, he⟩ := twoFibreProduct_exists_iso_of_components f g T x x
      (asIso β) (Iso.refl _) hgaut
    refine ⟨e.hom, ?_⟩
    show (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g).app ⟨op T⟩).toFunctor.mapIso e).hom = β
    rw [he]
    exact rfl

end HodgeAtoms.Stack
