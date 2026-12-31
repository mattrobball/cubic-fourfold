module

import HodgeAtoms.Nodes.Stack.transport
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with

/-! # Representability is preserved by postcomposition with a sectioned fully faithful map

The fibre-product representation of `a` along `t ≫ k'` uses the same algebraic space to represent
the pullback of `a ≫ k` along `t`: the fully faithful components of `k` identify the fibres, and
`k' ≫ k ≅ 𝟙` identifies the projection to the test scheme. Thus the property of that projection
is preserved. In the identity case this is the original representability witness.
-/

public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- If `a : A ⟶ G` is representable by algebraic spaces with property `P`, `k : G ⟶ G'` has
fully faithful components, `k' : G' ⟶ G` satisfies `k' ≫ k ≅ 𝟙 G'`, and `G'` has groupoid
fibres, then `a ≫ k` is representable by algebraic spaces with property `P`. For each test map,
the same space represents the transported fibre product: full faithfulness identifies its fibres,
and the section isomorphism identifies its projection to the test scheme, preserving `P`. -/
theorem isRepresentableWith_comp_of_section (P : BaseHomProperty.{u})
    {A G G' : SchPseudofunctor.{u}} (a : A ⟶ G) (k : G ⟶ G') (k' : G' ⟶ G)
    (hk : ∀ b : Scheme.{u}ᵒᵖ, (k.app ⟨b⟩).toFunctor.Full ∧ (k.app ⟨b⟩).toFunctor.Faithful)
    (σ : k' ≫ k ≅ 𝟙 G') (hG' : IsGroupoidValued G') (ha : IsRepresentableWith P a) :
    IsRepresentableWith P (a ≫ k) := by
  obtain ⟨hA, -, hR⟩ := ha
  refine ⟨hA, hG', fun T t => ?_⟩
  obtain ⟨R, hP⟩ := hR T (t ≫ k')
  have hk' : ∀ b : Scheme.{u}ᵒᵖ, (k.app ⟨b⟩).toFunctor.FullyFaithful := fun b => by
    obtain ⟨h1, h2⟩ := hk b
    exact Functor.FullyFaithful.ofFullyFaithful _
  let t₀ : (schemeStack T).toSchPseudofunctor ⟶ G' := t
  exact ⟨spaceRep_transport (Iso.refl _) (α_ t₀ k' k ≪≫ whiskerLeftIso t₀ σ ≪≫ ρ_ t₀) hk' R,
    by rw [spaceRep_transport_toBase]; exact hP⟩

end HodgeAtoms.Stack
