module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.pushforward_functor
public import Mathlib.CategoryTheory.Equivalence
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.two_term_slice_exact_helper

public section

universe w v u

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

@[blueprint "def.stack_layer.users.normal_cone.two_term_quasi_isomorphism_invariance_slice_pushforward_full"]
theorem twoTermQuasiIsomorphism_invariance_slice_pushforward_full
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {A B A' B' : Sheaf J AddCommGrpCat.{w}}
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {d : A ⟶ B} {d' : A' ⟶ B'}
    [HasKernel d] [HasKernel d'] [HasCokernel d] [HasCokernel d']
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
    (_hker : IsIso (Limits.kernel.map d d' φ₀ φ₁ comm))
    (_hcoker : IsIso (Limits.cokernel.map d d' φ₀ φ₁ comm.symm)) :
    ∀ U : C,
      let restrict := J.overPullback AddCommGrpCat U
      let F := QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁)
        (restrict.map_commSq (CommSq.mk comm)).w
      F.Full := by
  intro U restrict F
  refine ⟨fun {x y} w => ?_⟩
  obtain ⟨u, hu, -⟩ :=
    TwoTermSliceExact.twoTermSlicePushforward_full_aux J φ₀ φ₁ comm _hker _hcoker U w
  exact ⟨u, hu⟩

end HodgeAtoms.Stack
