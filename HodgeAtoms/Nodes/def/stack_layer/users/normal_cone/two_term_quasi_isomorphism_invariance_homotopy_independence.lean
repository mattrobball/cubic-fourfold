module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.pushforward_functor
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.joint_monoidal_assignment.base_data
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.joint_monoidal_assignment.homotopy_modification
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack

@[expose] public section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

/-- Step of the quasi-isomorphism invariance: homotopic quasi-isomorphisms induce naturally
isomorphic strong transformations with invertible components. -/
@[blueprint "def.stack_layer.users.normal_cone.two_term_quasi_isomorphism_invariance_homotopy_independence"]
theorem twoTermQuasiIsomorphism_invariance_homotopy_independence
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {A B A' B' : Sheaf J AddCommGrpCat.{w}}
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {d : A ⟶ B} {d' : A' ⟶ B'}
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d') :
    (∀ (φ'₀ : A ⟶ A') (φ'₁ : B ⟶ B')
      (comm' : d ≫ φ'₁ = φ'₀ ≫ d')
      (h : B ⟶ A') (hh₀ : d ≫ h = φ'₀ - φ₀) (hh₁ : h ≫ d' = φ'₁ - φ₁),
      (∃ η : Pseudofunctor.StrongTrans (abelianQuotientStack J A B d)
          (abelianQuotientStack J A' B' d'),
        (∀ U : C,
          η.app ⟨op U⟩ =
            ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w)).toCatHom) ∧
        ∃ η' : Pseudofunctor.StrongTrans (abelianQuotientStack J A B d)
            (abelianQuotientStack J A' B' d'),
          (∀ U : C,
            η'.app ⟨op U⟩ =
              ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ'₀) (restrict.map φ'₁) (restrict.map_commSq (CommSq.mk comm')).w)).toCatHom) ∧
          ∃ Γ : Pseudofunctor.StrongTrans.Modification η η',
            ∀ X, IsIso (Γ.app X))) := by
  intro φ'₀ φ'₁ comm' h hh₀ hh₁
  classical
  obtain ⟨F, hSpec⟩ := QuotientObject.MonoidalStackMorphism.exists_fiberCompatible_sum_zero
    (J := J) d d'
  have hF := hSpec.1
  let η := F.trans φ₀ φ₁ comm
  let η' := F.trans φ'₀ φ'₁ comm'
  have hη : ∀ U : C,
      η.app ⟨op U⟩ =
        ((let restrict := J.overPullback AddCommGrpCat U;
          HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U)
            (restrict.map φ₀) (restrict.map φ₁)
            (restrict.map_commSq (CommSq.mk comm)).w)).toCatHom :=
    fun U => hF.1 φ₀ φ₁ comm U
  have hη' : ∀ U : C,
      η'.app ⟨op U⟩ =
        ((let restrict := J.overPullback AddCommGrpCat U;
          HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U)
            (restrict.map φ'₀) (restrict.map φ'₁)
            (restrict.map_commSq (CommSq.mk comm')).w)).toCatHom :=
    fun U => hF.1 φ'₀ φ'₁ comm' U
  obtain ⟨Γ, hIso, -, -⟩ :=
    QuotientObject.MonoidalStackMorphism.exists_homotopy_modification
      F hF φ₀ φ'₀ φ₁ φ'₁ comm comm' h hh₀ hh₁
  refine ⟨η, hη, η', hη', Γ, ?_⟩
  intro X
  simpa using hIso X.as.unop

end HodgeAtoms.Stack
