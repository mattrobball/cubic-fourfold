module

public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward_public.equivariantChowPushforward
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chern_cap
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_total_pullback_public.conormalSurjectionTotalPullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.vectorBundleZeroSectionOver
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward_composition
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.induced_constant_rank
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.off_diagonal.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.of_closed_immersion

/-!
# Diagonal rank-locus self-intersection from the induced-embedding vertex identity
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans DirectSum

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "inc[" Z ", " i "]" => DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup Z v) i

/-- On the rank-`s` locus `L` of `N`, the rank-`s` conormal pullback of a class pushed forward from
`L` to `F` and then to `X` equals the cap with `c_s(N|_L)`, assuming the integral-class
specialization-to-zero-section identity for induced normal cone embeddings. -/
theorem conormalSurjectionRankPullback_push_eq_chern_of_induced_vertex
    {F X : AffineEquivariantDMStack k r}
    (i : F.action.action ⟶ X.action.action)
    (hi : IsClosedImmersion
      (coherentActionUnderlyingMap Tgrp F.stack F.action X.stack X.action i).left)
    (hiProp : IsProperMorphismDMStacks F.isDM X.isDM
      (coherentActionUnderlyingMap Tgrp F.stack F.action X.stack X.action i))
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
            (Submodule.Quotient.mk (Finsupp.single T 1))))
    (s : ℕ) (v : ℤ) (y : EquivariantChowGroup (equivariantRankLocus F N s).locus v) :
    let L := equivariantRankLocus F N s
    let c := equivariantChowChernClass L.locus
      (stackFiniteLocallyFree_pullback (equivariantQuotientMap L.locus F L.inclusion) N) s
    inc[L.locus, v - (s : ℤ)] (conormalSurjectionRankPullback i hi q s v
        (equivariantChowPushforward F X i hiProp v
          (equivariantChowPushforward L.locus F L.inclusion L.proper v y))) =
      equivariantOpCap L.locus
        ⟨c.val, equivariantOperationalChowClass_mem_ring L.locus (s : ℤ) c⟩ (inc[L.locus, v] y) := by
  intro L c
  have hc : IsClosedImmersion
      (coherentActionUnderlyingMap Tgrp L.locus.stack L.locus.action X.stack X.action
        (L.inclusion ≫ i)).left :=
    isClosedImmersion_coherentActionUnderlyingMap_comp L.inclusion i L.isClosed hi
  have hp : IsProperMorphismDMStacks L.locus.isDM X.isDM
      (coherentActionUnderlyingMap Tgrp L.locus.stack L.locus.action X.stack X.action
        (L.inclusion ≫ i)) :=
    isProperMorphismDMStacks_of_isClosedImmersion L.locus.isDM X.isDM
      (coherentActionUnderlyingMap Tgrp L.locus.stack L.locus.action X.stack X.action
        (L.inclusion ≫ i)) hc
  have he : equivariantChowPushforward F X i hiProp v
        (equivariantChowPushforward L.locus F L.inclusion L.proper v y) =
      equivariantChowPushforward L.locus X (L.inclusion ≫ i) hp v y :=
    LinearMap.congr_fun
      (equivariantChowPushforwardComposition L.locus F X L.inclusion i (L.inclusion ≫ i)
        (Iso.refl _) L.proper hiProp hp v) y
  rw [conormalSurjectionRankPullback_eq, he]
  exact conormalSurjectionPullback_push_eq_chern_of_induced_vertex (L.inclusion ≫ i) hc hp
    (L.restriction hi q) s L.rank_eq (hvertex s) v y

end HodgeAtoms.Stack
