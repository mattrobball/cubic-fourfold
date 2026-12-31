module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.pushforward_functor
public import Mathlib.CategoryTheory.Equivalence
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.two_term_quasi_isomorphism_invariance_slice_pushforward_full
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.two_term_quasi_isomorphism_invariance_slice_pushforward_faithful

public section

universe w v u

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

@[blueprint "def.stack_layer.users.normal_cone.two_term_quasi_isomorphism_invariance_slice_fully_faithful"]
theorem twoTermQuasiIsomorphism_invariance_slice_pushforward_fullyFaithful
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
      Nonempty F.FullyFaithful := by
  intro U
  have hFull : (let restrict := J.overPullback AddCommGrpCat U
      let F := QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁)
        (restrict.map_commSq (CommSq.mk comm)).w
      F.Full) :=
    twoTermQuasiIsomorphism_invariance_slice_pushforward_full φ₀ φ₁ comm _hker _hcoker U
  have hFaith : (let restrict := J.overPullback AddCommGrpCat U
      let F := QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁)
        (restrict.map_commSq (CommSq.mk comm)).w
      F.Faithful) :=
    twoTermQuasiIsomorphism_invariance_slice_pushforward_faithful φ₀ φ₁ comm _hker _hcoker U
  letI := hFull
  letI := hFaith
  exact ⟨Functor.FullyFaithful.ofFullyFaithful _⟩

end HodgeAtoms.Stack
