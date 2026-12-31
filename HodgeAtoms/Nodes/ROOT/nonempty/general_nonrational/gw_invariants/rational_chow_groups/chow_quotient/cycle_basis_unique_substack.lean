module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- An integral closed substack is determined by the closure of its generic
point. -/
@[blueprint "stack_rational_cycle_basis_comparison_unique_substack"]
theorem rationalCycleBasisUniqueSubstack {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (_hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (W₁ W₂ : IntegralClosedSubstack X) (ξ : StackPoints X.X) :
    (∀ (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) W₁.W.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) t →
      IsRepresentableWith (HoldsViaSome @Surjective) t →
      closure {ξ} = Set.range (StackPoints.ofScheme
        (t.vcomp (ClosedSubstack.inclusionOver X W₁.W).left))) →
    (∀ (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) W₂.W.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) t →
      IsRepresentableWith (HoldsViaSome @Surjective) t →
      closure {ξ} = Set.range (StackPoints.ofScheme
        (t.vcomp (ClosedSubstack.inclusionOver X W₂.W).left))) →
    W₁ = W₂ := by
  intro hW1 hW2
  obtain ⟨i₁, hi₁, hi₁mk⟩ := W₁.W.exists_isClosedEmbedding_points
  obtain ⟨i₂, hi₂, hi₂mk⟩ := W₂.W.exists_isClosedEmbedding_points
  have range_eq : ∀ (W : IntegralClosedSubstack X)
      (i : dmFiniteTypeProperStacks.points W.W.toStack → StackPoints X.X),
      (∀ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
        i (show dmFiniteTypeProperStacks.points W.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) =
          (show StackPoints X.X from
            Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩)) →
      (∀ (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) W.W.toStack),
        IsRepresentableWith (HoldsViaSome @Etale) t →
        IsRepresentableWith (HoldsViaSome @Surjective) t →
        closure {ξ} = Set.range (StackPoints.ofScheme
          (t.vcomp (ClosedSubstack.inclusionOver X W.W).left))) →
      Set.range i = closure {ξ} := by
    intro W i himk hW
    obtain ⟨U, t, he, hs⟩ := W.etaleAtlas_exists
    have hsmooth : IsRepresentableWith (HoldsViaSome @Smooth) t :=
      ⟨he.1, he.2.1, fun T a => (he.2.2 T a).imp fun R hR => hR.imp fun π hπ => by
        have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
        infer_instance⟩
    have hsurj : Function.Surjective (StackPoints.ofScheme t) :=
      smoothAtlas_pointOfScheme_surjective W.W.toStack ⟨U, t, hsmooth, hs⟩
    have hcomp : ∀ s : U, i (StackPoints.ofScheme t s) =
        StackPoints.ofScheme (t.vcomp (ClosedSubstack.inclusionOver X W.W).left) s := by
      intro s
      exact himk ⟨Spec (U.residueField s), ⟨U.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, _⟩
    have hr := hW U t he hs
    apply le_antisymm
    · intro y hy
      obtain ⟨q, rfl⟩ := hy
      obtain ⟨s, hq⟩ := hsurj q
      rw [← hq, hcomp s, hr]
      exact ⟨s, rfl⟩
    · rw [hr]
      intro y hy
      obtain ⟨s, rfl⟩ := hy
      exact ⟨StackPoints.ofScheme t s, hcomp s⟩
  have range₁ : Set.range i₁ = closure {ξ} := range_eq W₁ i₁ hi₁mk hW1
  have range₂ : Set.range i₂ = closure {ξ} := range_eq W₂ i₂ hi₂mk hW2
  have hle : ∀ (V₁ V₂ : IntegralClosedSubstack X)
      (j₁ : dmFiniteTypeProperStacks.points V₁.W.toStack → StackPoints X.X)
      (j₂ : dmFiniteTypeProperStacks.points V₂.W.toStack → StackPoints X.X),
      (∀ a : StackFieldPoint V₁.W.toStack.toSchPseudofunctor,
        j₁ (show dmFiniteTypeProperStacks.points V₁.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) =
          (show StackPoints X.X from
            Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩)) →
      (∀ a : StackFieldPoint V₂.W.toStack.toSchPseudofunctor,
        j₂ (show dmFiniteTypeProperStacks.points V₂.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) =
          (show StackPoints X.X from
            Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩)) →
      Set.range j₁ = Set.range j₂ → V₁.W ≤ V₂.W := by
    intro V₁ V₂ j₁ j₂ h₁ h₂ hr
    apply ClosedSubstack.le_iff.mpr
    intro T z hz
    refine IntegralClosedSubstack.map_mem_of_fieldPoints V₁ (V₁.W.inclusionOver X).left V₂.W
      (fun a => ?_) T ⟨z, hz⟩
    obtain ⟨q, hq⟩ : j₁ (show dmFiniteTypeProperStacks.points V₁.W.toStack from
        Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈ Set.range j₂ := hr ▸ ⟨_, rfl⟩
    induction q using Quot.ind with
    | mk b =>
      exact ClosedSubstack.mem_of_points_eq V₂.W ⟨a.S, a.isSpecOfField, a.x.obj⟩
        ⟨b.S, b.isSpecOfField, b.x.obj⟩ (by rw [← h₁ a, ← hq]; exact h₂ ⟨b.S, b.isSpecOfField, b.x⟩)
        b.x.property
  have hW : W₁.W = W₂.W :=
    le_antisymm (hle W₁ W₂ i₁ i₂ hi₁mk hi₂mk (range₁.trans range₂.symm))
      (hle W₂ W₁ i₂ i₁ hi₂mk hi₁mk (range₂.trans range₁.symm))
  clear i₁ hi₁ hi₁mk i₂ hi₂ hi₂mk range₁ range₂ hW1 hW2 hle
  obtain ⟨s₁, f₁, d₁, V₁, irr₁, ex₁, red₁, dim₁, hdim₁⟩ := W₁
  obtain ⟨s₂, f₂, d₂, V₂, irr₂, ex₂, red₂, dim₂, hdim₂⟩ := W₂
  simp only at hW
  subst hW
  obtain ⟨U, p, he, hs⟩ := ex₁
  obtain rfl : dim₁ = dim₂ := (hdim₁ U p he hs).symm.trans (hdim₂ U p he hs)
  rfl

end HodgeAtoms.Stack
