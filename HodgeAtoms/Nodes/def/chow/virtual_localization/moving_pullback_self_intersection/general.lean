module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_total_pullback_public.conormalSurjectionTotalPullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.vectorBundleZeroSectionOver
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.assembly
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.diagonal
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.of_closed_immersion

/-!
# Localized self-intersection formula from the induced-embedding vertex identity
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans DirectSum

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- The localized equivariant self-intersection formula for an arbitrary equivariant closed
immersion and conormal surjection, reduced to the integral-class specialization-to-zero-section
identity for induced normal cone embeddings. -/
theorem localizedConormalSurjectionPullback_push_of_induced_vertex
    {F X : AffineEquivariantDMStack k r}
    (i : F.action.action ⟶ X.action.action)
    (hi : IsClosedImmersion
      (coherentActionUnderlyingMap Tgrp F.stack F.action X.stack X.action i).left)
    {N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X}
    (q : StackConormalSurjection (equivariantQuotientMap F X i) N)
    (hvertex : ∀ (s : ℕ) {W Z : StackOver (Spec (CommRingCat.of k))} (w : StackOver.Hom W Z)
      (_ : IsClosedImmersion w.left) (hW : IsSeparatedDMFiniteType W)
      (hZ : IsSeparatedDMFiniteType Z) (hwProp : IsProperMorphismDMStacks hW hZ w)
      {F₀ X₀ : StackInGroupoids.{u}} {f₀ : StackInGroupoids.Hom F₀ X₀}
      (_ : IsClosedImmersion f₀) {N₀ : StackFiniteLocallyFreeModule F₀}
      {pW : StackInGroupoids.Hom W.X F₀} {pZ : StackInGroupoids.Hom Z.X X₀}
      (cell : (show W.X.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor from pW) ≫
          (show F₀.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from f₀) ≅
        (show W.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from w.left) ≫
          (show Z.X.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from pZ))
      (_ : IsTwoCartesian pW w.left f₀ pZ)
      (_ : IsRepresentableWith (HoldsViaSome @Smooth) pZ)
      (q₀ : StackConormalSurjection f₀ N₀)
      (G : NormalConeEmbeddingInBundle w hW s (stackFiniteLocallyFree_pullback pW N₀))
      (_ : G.IsInducedBy pZ cell q₀) (a : ℤ)
      (hs₀ : IsProperMorphismDMStacks hW G.bundleFinite
        (vectorBundleZeroSectionOver W hW.1 (stackFiniteLocallyFree_pullback pW N₀) G.bundle))
      (T : {T : IntegralClosedSubstack W //
        T.dimension = WithBot.some (Int.toNat a : ℕ∞) ∧ 0 ≤ a}),
      chowProperPushforward k a G.coneFinite G.bundleFinite G.embed G.embedProper
          ((stackDeformationSpecialization_existsUnique G.deformation hZ G.deformationFinite
            G.parameterFlat G.openFlat G.openDim a).exists.choose
            (chowProperPushforward k a hW hZ w hwProp
              ((rationalChowQuotientComparison W hW a).exists.choose
                (Submodule.Quotient.mk (Finsupp.single T 1))))) =
        chowProperPushforward k a hW G.bundleFinite
          (vectorBundleZeroSectionOver W hW.1 (stackFiniteLocallyFree_pullback pW N₀) G.bundle) hs₀
          ((rationalChowQuotientComparison W hW a).exists.choose
            (Submodule.Quotient.mk (Finsupp.single T 1)))) :
    ∃ hiProp : IsProperMorphismDMStacks F.isDM X.isDM
        (coherentActionUnderlyingMap Tgrp F.stack F.action X.stack X.action i),
      ∀ a : LocalizedEquivariantChow F,
        localizedConormalSurjectionPullback i hi q
            (localizedEquivariantChowPushforward F X i hiProp a) =
          localizedRankwiseTopChernCap F N a := by
  have hiProp : IsProperMorphismDMStacks F.isDM X.isDM
      (coherentActionUnderlyingMap Tgrp F.stack F.action X.stack X.action i) :=
    isProperMorphismDMStacks_of_isClosedImmersion F.isDM X.isDM
      (coherentActionUnderlyingMap Tgrp F.stack F.action X.stack X.action i) hi
  refine ⟨hiProp, fun a => localizedConormalSurjectionPullback_push_of_rank i hi hiProp q ?_ a⟩
  intro s v y
  exact conormalSurjectionRankPullback_push_eq_chern_of_induced_vertex i hi hiProp q hvertex s v y

end HodgeAtoms.Stack
