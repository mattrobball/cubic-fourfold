module

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.two_term_quasi_isomorphism_invariance_slice_equivalence
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf

public noncomputable section
open CategoryTheory Opposite Limits
namespace HodgeAtoms.Stack.CotangentLocal

/-- The slice pushforward along a chain map that is an isomorphism on kernel
and cokernel is an equivalence. -/
theorem pushforward_slice_isEquivalence_of_isIso {C : Type 1} [SmallCategory C]
    {J : GrothendieckTopology C}
    [∀ U : C, HasWeakSheafify (J.over U) (Type 1)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type 1)]
    {A B A' B' : Sheaf J AddCommGrpCat.{1}} {d : A ⟶ B} {d' : A' ⟶ B'}
    [HasKernel d] [HasKernel d'] [HasCokernel d] [HasCokernel d']
    {φ₀ : A ⟶ A'} {φ₁ : B ⟶ B'} (comm : d ≫ φ₁ = φ₀ ≫ d')
    (hker : IsIso (kernel.map d d' φ₀ φ₁ comm))
    (hcoker : IsIso (cokernel.map d d' φ₀ φ₁ comm.symm)) (U : C) :
    (QuotientObject.pushforward (J := J.over U)
      ((J.overPullback AddCommGrpCat.{1} U).map φ₀)
      ((J.overPullback AddCommGrpCat.{1} U).map φ₁)
      ((J.overPullback AddCommGrpCat.{1} U).map_commSq (CommSq.mk comm)).w).IsEquivalence :=
  (twoTermQuasiIsomorphism_invariance_slice_equivalence φ₀ φ₁ comm hker hcoker U).1

end HodgeAtoms.Stack.CotangentLocal
