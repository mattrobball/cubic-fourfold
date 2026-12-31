module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_split_obstruction_restriction
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_dual
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.Concepts.normal_cone_bundle_virtual_pullback
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_split_obstruction_restriction.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.splitting_chern_cap
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.stage_reduction.component_pullback

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option autoImplicit false
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "étale[" N "]" =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj (stackFiniteLocallyFree_toEtale N)

/-- **The cone identity for a class pushed forward from an open and closed substack.** Let
`w : W ⟶ X` be a closed immersion that factors through an open and closed substack `j : Z ⟶ X`, with
a surjection from the dual of a bundle `N` to its conormal sheaf and the induced embedding `G` of the
normal cone. If the restriction to `W` of an obstruction theory `E` of `Z` splits with fixed part an obstruction
theory `E'` of `W` and moving part `N₁^∨ ⟶ N^∨`, then the pullback along `G` of the push-forward of
the virtual class of `Z` is the cap of the virtual class of `W` with the top Chern class of `N₁`. -/
theorem virtualPullback_push_eq_chernCap_of_split
    {k : Type} [Field k] {W X Z B B' : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
    (hW : IsSeparatedDMFiniteType W) (hX : IsSeparatedDMFiniteType X)
    (hZ : IsSeparatedDMFiniteType Z)
    (hB : SmoothAlgebraicStackOfDimension B b) (hB' : SmoothAlgebraicStackOfDimension B' b)
    (hBase : B' = B)
    (w : StackOver.Hom W X) (w₁ : StackOver.Hom W Z) (j : StackOver.Hom Z X)
    (hj : representableOpenImmersion X.X.toSchPseudofunctor Z.X.toSchPseudofunctor j.left)
    (hjc : HodgeAtoms.Stack.IsClosedImmersion j.left)
    (hjp : IsProperMorphismDMStacks hZ hX j)
    (κ : (w₁.left ≫ j.left : W.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅ w.left)
    (p : StackOver.Hom Z B) (q : StackOver.Hom W B')
    (e : (w₁.left ≫ p.left : W.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅
      q.left ≫ (eqToHom (congrArg StackOver.toOver hBase)).left)
    {r₁ r₀ t₁ t₀ c : ℕ}
    (E : RelativePerfectObstructionTheory p.left hZ.1 hB.1)
    (hE : BehrendFantechiConeWitness hZ hB p E r₁ r₀)
    (E' : RelativePerfectObstructionTheory q.left hW.1 hB'.1)
    (hE' : BehrendFantechiConeWitness hW hB' q E' t₁ t₀)
    {F₀ X₀ : StackInGroupoids.{0}} {f : StackInGroupoids.Hom F₀ X₀}
    {N : StackFiniteLocallyFreeModule F₀} (ν : StackConormalSurjection f N)
    (hN : ∀ (x : F₀.toSchPseudofunctor.CoGrothendieck) (t : x.base), (N.pullback x).rank t = c)
    (pW : StackInGroupoids.Hom W.X F₀) (pX : StackInGroupoids.Hom X.X X₀)
    (cell : (show W.X.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor from pW) ≫
        (show F₀.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from f) ≅
      (show W.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from w.left) ≫
        (show X.X.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from pX))
    (cartesian : IsTwoCartesian pW w.left f pX)
    (smooth : IsRepresentableWith (HoldsViaSome @Smooth) pX)
    (closed : HodgeAtoms.Stack.IsClosedImmersion f)
    (G : NormalConeEmbeddingInBundle w hW c (stackFiniteLocallyFree_pullback pW N))
    (hG : G.IsInducedBy pX cell ν)
    (N₁ : StackFiniteLocallyFreeModule W.X) (c₁ : ℕ)
    (hN₁ : ∀ (x : W.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (N₁.pullback x).rank t = c₁)
    (split : IsSplitObstructionRestriction hW.1 hZ.1 hB.1 hB'.1 w₁.left p.left q.left
      (eqToHom (congrArg StackOver.toOver hBase)).left e E E'
      (étale[stackFiniteLocallyFree_pullback pW (stackFiniteLocallyFree_dual N)])
      (étale[stackFiniteLocallyFree_dual N₁]))
    {m m' n : ℤ} (hm : b + (r₀ : ℤ) - r₁ = m) (hm' : b + (t₀ : ℤ) - t₁ = m')
    (hn : m - (c : ℤ) = n) (hn' : m' - (c₁ : ℤ) = n) :
    rationalChowReindex (X := W.X) hn (normalConeBundleVirtualPullback G hX m
        (chowProperPushforward k m hZ hX j hjp (rationalChowReindex (X := Z.X) hm
          (behrendFantechiVirtualClass hZ hB p E hE)))) =
      rationalChowReindex (X := W.X) hn' (chernOperationsDMStacks W hW N₁ c₁ hN₁ c₁ m'
        (rationalChowReindex (X := W.X) hm' (behrendFantechiVirtualClass hW hB' q E' hE'))) := by
  subst hBase
  subst hm hm' hn'
  obtain ⟨cell₁, G₁, cart₁, smooth₁, hG₁, push⟩ := virtualPullback_push_of_open_closed hW hX hZ
    w w₁ j hj hjc hjp κ ν hN pW pX cell cartesian smooth closed G hG
  obtain ⟨K, u, v, d, tri, σ, arrows⟩ := (isSplitObstructionRestriction_iff ..).mp split
  rw [rationalChowReindex_rfl, rationalChowReindex_rfl, rationalChowReindex_rfl, push]
  exact virtualPullback_eq_chernCap_of_splitting hW hZ hB w₁ p q e E hE E' hE' ν pW
    (j.left.vcomp pX) cell₁ cart₁ smooth₁ closed G₁ hG₁ _ (Iso.refl _) N₁ c₁ hN₁ _ (Iso.refl _)
    K u v d tri σ arrows hn

end HodgeAtoms
