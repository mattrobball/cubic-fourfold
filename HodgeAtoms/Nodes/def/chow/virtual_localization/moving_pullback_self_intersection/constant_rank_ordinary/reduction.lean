module

public import HodgeAtoms.Nodes.Concepts.normal_cone_bundle_virtual_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.rational_chow_zero_section_gysin
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.vectorBundleZeroSectionOver
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.off_diagonal.api

/-!
# The self-intersection formula, checked on integral classes
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Two linear maps out of a rational Chow group of a stack agree when they agree on the
classes of all integral closed substacks of that dimension. -/
theorem rationalChowGroup_linearMap_ext {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))} (hX : IsSeparatedDMFiniteType X) (a : ℤ)
    {M : Type*} [AddCommGroup M] [Module ℚ M] (f g : rationalChowGroup X.X a →ₗ[ℚ] M)
    (h : ∀ T : {T : IntegralClosedSubstack X //
        T.dimension = WithBot.some (Int.toNat a : ℕ∞) ∧ 0 ≤ a},
      f ((rationalChowQuotientComparison X hX a).exists.choose
          (Submodule.Quotient.mk (Finsupp.single T 1))) =
        g ((rationalChowQuotientComparison X hX a).exists.choose
          (Submodule.Quotient.mk (Finsupp.single T 1)))) :
    f = g := by
  refine LinearMap.ext fun β => ?_
  obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective _
    ((rationalChowQuotientComparison X hX a).exists.choose.symm β)
  have hβ : β = (rationalChowQuotientComparison X hX a).exists.choose
      (Submodule.Quotient.mk c) := by
    rw [hc, LinearEquiv.apply_symm_apply]
  rw [hβ]
  clear hc hβ
  induction c using Finsupp.induction_linear with
  | zero => rw [Submodule.Quotient.mk_zero, map_zero, map_zero, map_zero]
  | add c d hc hd =>
    rw [Submodule.Quotient.mk_add, map_add, map_add, map_add, hc, hd]
  | single T q =>
    rw [← Finsupp.smul_single_one T q, Submodule.Quotient.mk_smul, map_smul, map_smul, map_smul,
      h T]

/-- The virtual pullback of a pushforward from the source of the immersion is the zero-section
Gysin map of the pushforward along the zero section, once this holds before Gysin on the class of
every integral closed substack of the source: specialization followed by the cone embedding is
the pushforward along the zero section. -/
theorem normalConeBundleVirtualPullback_push_eq_gysin_of_integral {K : Type u} [Field K]
    {W Z : StackOver (Spec (CommRingCat.of K))} {w : StackOver.Hom W Z}
    {hW : IsSeparatedDMFiniteType W} (hZ : IsSeparatedDMFiniteType Z)
    (hwProp : IsProperMorphismDMStacks hW hZ w)
    {s : ℕ} {E : StackFiniteLocallyFreeModule W.X}
    (G : NormalConeEmbeddingInBundle w hW s E) (a : ℤ)
    (hs₀ : IsProperMorphismDMStacks hW G.bundleFinite
      (vectorBundleZeroSectionOver W hW.1 E G.bundle))
    (hint : ∀ T : {T : IntegralClosedSubstack W //
        T.dimension = WithBot.some (Int.toNat a : ℕ∞) ∧ 0 ≤ a},
      chowProperPushforward K a G.coneFinite G.bundleFinite G.embed G.embedProper
          ((stackDeformationSpecialization_existsUnique G.deformation hZ G.deformationFinite
            G.parameterFlat G.openFlat G.openDim a).exists.choose
            (chowProperPushforward K a hW hZ w hwProp
              ((rationalChowQuotientComparison W hW a).exists.choose
                (Submodule.Quotient.mk (Finsupp.single T 1))))) =
        chowProperPushforward K a hW G.bundleFinite
          (vectorBundleZeroSectionOver W hW.1 E G.bundle) hs₀
          ((rationalChowQuotientComparison W hW a).exists.choose
            (Submodule.Quotient.mk (Finsupp.single T 1))))
    (β : rationalChowGroup W.X a) :
    normalConeBundleVirtualPullback G hZ a (chowProperPushforward K a hW hZ w hwProp β) =
      rationalChowZeroSectionGysin W hW s E G.bundle G.bundleFinite G.bundleFlat G.bundleDim
        (a - (s : ℤ))
        (rationalChowReindex (Int.sub_add_cancel a (s : ℤ)).symm
          (chowProperPushforward K a hW G.bundleFinite
            (vectorBundleZeroSectionOver W hW.1 E G.bundle) hs₀ β)) := by
  have hmaps := rationalChowGroup_linearMap_ext hW a
    ((chowProperPushforward K a G.coneFinite G.bundleFinite G.embed G.embedProper).comp
      (((stackDeformationSpecialization_existsUnique G.deformation hZ G.deformationFinite
        G.parameterFlat G.openFlat G.openDim a).exists.choose).comp
        (chowProperPushforward K a hW hZ w hwProp)))
    (chowProperPushforward K a hW G.bundleFinite
      (vectorBundleZeroSectionOver W hW.1 E G.bundle) hs₀) hint
  exact normalConeBundleVirtualPullback_eq_of_embed_spec G hZ a _ _
    (LinearMap.congr_fun hmaps β)

end HodgeAtoms.Stack
