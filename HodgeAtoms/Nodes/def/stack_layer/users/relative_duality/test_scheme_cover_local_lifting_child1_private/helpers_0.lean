module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api

@[expose] public section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

section Helpers

open Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory

/-- A morphism of algebraic spaces is étale when each base change to a scheme is an algebraic
space whose projection to that scheme is étale on some étale presentation. -/
theorem isEtaleSpaceHom_of_isPullback {A B : AlgSpace.{u}} (φ : A ⟶ B)
    (h : ∀ (T : Scheme.{u}) (t : yoneda.obj T ⟶ B.obj),
      ∃ (P : SchemePresheaf.{u}) (_ : IsAlgebraicSpace P) (p₁ : P ⟶ A.obj)
        (p₂ : P ⟶ yoneda.obj T),
        IsPullback p₁ p₂ φ.hom t ∧ HoldsViaSome @Etale p₂) :
    IsEtaleSpaceHom φ := by
  have hgpd : ∀ Z : AlgSpace.{u}, IsGroupoidValued (ofAlgSpace Z).toSchPseudofunctor :=
    fun Z T => (ofAlgSpace Z).isGroupoid _
  rw [isEtaleSpaceHom_iff]
  refine ⟨hgpd A, hgpd B, fun T t => ?_⟩
  obtain ⟨P, hP, p₁, p₂, hpb, hq⟩ := h T (homOfStrongTrans t)
  obtain ⟨R, e, hR⟩ := exists_spaceRep_toBase_eq
    (m := HodgeAtoms.Stack.ofPresheafHom φ.hom) (t := t) hP hpb
  refine ⟨R, ?_⟩
  have key : ∀ {S S' : SchemePresheaf.{u}} (e : S = S') (q : S' ⟶ yoneda.obj T),
      HoldsViaSome @Etale q → HoldsViaSome @Etale (eqToHom e ≫ q) := by
    rintro _ _ rfl q hq
    simpa using hq
  rw [hR]
  exact key e p₂ hq







end Helpers


end HodgeAtoms.Stack
