module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_proper
public import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom
public import StacksFrontier.AlgebraicGeometry.Spaces.ProperSmallerBase
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallerBaseRestriction

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack.StacksBridge

universe u

namespace HodgeAtoms.Stack

/-- Properness of `q` in the project sense (`IsProperHom`) gives properness of the structural
morphism of the restriction of `X` to a big fppf site containing `Spec K` and the scheme of an
étale presentation of `X`, in the sense of StacksFrontier. -/
@[blueprint "def.stack_layer.users.prestable_curves.whole_fiber_restriction_is_proper"]
theorem wholeFiberRestriction_isProper
    (K : Type u) [Field K]
    (X : SchemePresheaf.{u}) (hX : Spaces.IsAlgebraicSpace X)
    (q : X ⟶ yoneda.obj (Spec (CommRingCat.of K)))
    (hproper : IsProperHom q)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS : B.Contains (Spec (CommRingCat.of K)))
    (π : EtalePresentation X) (hπ : B.Contains π.U)
    (hG : Stacks.AlgebraicGeometry.IsAlgebraicSpace B (Spec (CommRingCat.of K)) hS
      (spaceRestriction B (Spec (CommRingCat.of K)) hS X q).toFunctor) :
    Stacks.AlgebraicGeometry.Space.IsProper B (Spec (CommRingCat.of K)) hS
      (Stacks.AlgebraicGeometry.Space.toYonedaId B (Spec (CommRingCat.of K)) hS
        (spaceRestriction B (Spec (CommRingCat.of K)) hS X q).toFunctor) := by
  let U : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS := Over.mk (𝟙 (B.obj hS))
  have h := (isProperHom_iff_isProper_spaceRestriction B (Spec (CommRingCat.of K)) hS U
    X hX q π hπ hG).mp hproper
  have heq := Stacks.AlgebraicGeometry.Space.relocalizeToYoneda_eq B (Spec (CommRingCat.of K))
    (Spec (CommRingCat.of K)) hS hS U.hom ⟨_, hG⟩
  have h2 : Stacks.AlgebraicGeometry.Space.IsProper B (Spec (CommRingCat.of K)) hS
      (Stacks.CategoryTheory.OverShriek.relocalizeToYoneda U.hom
        (spaceRestriction B (Spec (CommRingCat.of K)) hS X q).toFunctor) := by
    rw [← heq]
    exact (Stacks.AlgebraicGeometry.Space.isProper_isIso_comp_iff B (Spec (CommRingCat.of K)) hS _ _).mpr h
  exact (Stacks.AlgebraicGeometry.Space.isProper_relocalizeToYoneda_iff B (Spec (CommRingCat.of K))
    (Spec (CommRingCat.of K)) hS hS U.hom _ hG).mp h2

end HodgeAtoms.Stack
