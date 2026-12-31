module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.cycle_pushforward_single_spec
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.reduced_image_unique

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For a 2-commutative square of proper morphisms of separated finite-type Deligne–Mumford stacks
over a field `K`, the composite proper pushforwards of rational `k`-cycles agree. -/
@[blueprint "generically_finite_image.cycle_pushforward_of_iso"]
theorem cyclePushforward_comp_eq_of_iso {K : Type u} [Field K]
    {A B C D : StackOver (Spec (CommRingCat.of K))}
    (hA : IsDeligneMumford A.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack A ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack A)
    (hB : IsDeligneMumford B.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack B ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack B)
    (hC : IsDeligneMumford C.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack C ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack C)
    (hD : IsDeligneMumford D.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack D ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack D)
    (f₁ : StackOver.Hom A B) (g₁ : StackOver.Hom B D)
    (f₂ : StackOver.Hom A C) (g₂ : StackOver.Hom C D)
    (hf₁ : IsProperMorphismDMStacks hA hB f₁) (hg₁ : IsProperMorphismDMStacks hB hD g₁)
    (hf₂ : IsProperMorphismDMStacks hA hC f₂) (hg₂ : IsProperMorphismDMStacks hC hD g₂)
    (hiso : Nonempty (((show A.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor from f₁.left) ≫
        (show B.X.toSchPseudofunctor ⟶ D.X.toSchPseudofunctor from g₁.left)) ≅
      ((show A.X.toSchPseudofunctor ⟶ C.X.toSchPseudofunctor from f₂.left) ≫
        (show C.X.toSchPseudofunctor ⟶ D.X.toSchPseudofunctor from g₂.left))))
    (k : ℤ) :
    (cyclePushforward hB hD g₁ hg₁ k).comp (cyclePushforward hA hB f₁ hf₁ k) =
      (cyclePushforward hC hD g₂ hg₂ k).comp (cyclePushforward hA hC f₂ hf₂ k) := by
  classical
  have hc₁ : IsProperMorphismDMStacks hA hD (show A.toOver ⟶ D.toOver from f₁ ≫ g₁) :=
    dmStackProperComposition hA hB hD f₁ g₁ hf₁ hg₁
  have hc₂ : IsProperMorphismDMStacks hA hD (show A.toOver ⟶ D.toOver from f₂ ≫ g₂) :=
    dmStackProperComposition hA hC hD f₂ g₂ hf₂ hg₂
  rw [← (properCyclePushforwardFunctoriality A hA k).2 B D hB hD f₁ g₁ hf₁ hg₁ hc₁,
      ← (properCyclePushforwardFunctoriality A hA k).2 C D hC hD f₂ g₂ hf₂ hg₂ hc₂]
  obtain ⟨e⟩ := hiso
  refine Finsupp.lhom_ext' fun w => LinearMap.ext_ring ?_
  change cyclePushforward hA hD (show A.toOver ⟶ D.toOver from f₁ ≫ g₁) hc₁ k (Finsupp.single w 1) =
    cyclePushforward hA hD (show A.toOver ⟶ D.toOver from f₂ ≫ g₂) hc₂ k (Finsupp.single w 1)
  obtain ⟨V₁, r₁, d₁, -, ⟨e₁⟩, hd₁, hdeg₁, hpos₁, hneg₁⟩ :=
    cyclePushforward_single_spec hA hD (show A.toOver ⟶ D.toOver from f₁ ≫ g₁) hc₁ k w
  obtain ⟨V₂, r₂, d₂, -, ⟨e₂⟩, hd₂, hdeg₂, hpos₂, hneg₂⟩ :=
    cyclePushforward_single_spec hA hD (show A.toOver ⟶ D.toOver from f₂ ≫ g₂) hc₂ k w
  let iW : w.1.W.toStack.toSchPseudofunctor ⟶ A.X.toSchPseudofunctor :=
    (w.1.W.inclusionOver A).left
  let e₁' : ((show w.1.W.toStack.toSchPseudofunctor ⟶ V₁.W.toStack.toSchPseudofunctor from r₁.left) ≫
      (show V₁.W.toStack.toSchPseudofunctor ⟶ D.X.toSchPseudofunctor from
        (V₁.W.inclusionOver D).left)) ≅
      iW ≫ ((show A.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor from f₁.left) ≫
        (show B.X.toSchPseudofunctor ⟶ D.X.toSchPseudofunctor from g₁.left)) := e₁
  let e₂' : ((show w.1.W.toStack.toSchPseudofunctor ⟶ V₂.W.toStack.toSchPseudofunctor from r₂.left) ≫
      (show V₂.W.toStack.toSchPseudofunctor ⟶ D.X.toSchPseudofunctor from
        (V₂.W.inclusionOver D).left)) ≅
      iW ≫ ((show A.X.toSchPseudofunctor ⟶ C.X.toSchPseudofunctor from f₂.left) ≫
        (show C.X.toSchPseudofunctor ⟶ D.X.toSchPseudofunctor from g₂.left)) := e₂
  have h12 : Nonempty (((show w.1.W.toStack.toSchPseudofunctor ⟶
        V₁.W.toStack.toSchPseudofunctor from r₁.left) ≫
      (show V₁.W.toStack.toSchPseudofunctor ⟶ D.X.toSchPseudofunctor from
        (V₁.W.inclusionOver D).left)) ≅
    (show w.1.W.toStack.toSchPseudofunctor ⟶
        V₂.W.toStack.toSchPseudofunctor from r₂.left) ≫
      (show V₂.W.toStack.toSchPseudofunctor ⟶ D.X.toSchPseudofunctor from
        (V₂.W.inclusionOver D).left)) :=
    ⟨e₁' ≪≫ Bicategory.whiskerLeftIso iW e ≪≫ e₂'.symm⟩
  have hVeq : V₁ = V₂ := reducedImage_unique w.1 V₁ V₂ r₁ r₂ h12 hd₁ hd₂
  subst hVeq
  have hdeq : d₁ = d₂ := HasCoarseDegree.unique h12 hdeg₁ hdeg₂
  subst hdeq
  by_cases hc : V₁.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k
  · rw [hpos₁ hc, hpos₂ hc]
  · rw [hneg₁ hc, hneg₂ hc]

end HodgeAtoms.Stack
