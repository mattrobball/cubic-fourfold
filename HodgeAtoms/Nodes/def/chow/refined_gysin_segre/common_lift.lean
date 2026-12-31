module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
import HodgeAtoms.Nodes.Concepts.dm_flat_pullback_iso_invariance
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat
import HodgeAtoms.Nodes.«def».chow.refined_gysin_proper
import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.flat_pullback_compat.section_divisor_flat_pullback_local_orders.vertical_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.two_fiber_product_pi1_fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.chow_proper_pushforward_iso_congr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.dm_iso_transfer_steps

/-! # One lift for the proper and the flat law of the refined Gysin pullback

For a proper and flat morphism `p : Z₁ ⟶ Z`, the proper law and the flat law each give a
morphism `Z₁ ×_Y Y' ⟶ Z ×_Y Y'` over `p`. Since `Z ×_Y Y' ⟶ Z` is fully faithful on fibres, the
two morphisms are isomorphic, so one morphism serves both laws. -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Two maps whose composites with a map that is fully faithful on fibres are isomorphic to the
same map are isomorphic. -/
private theorem nonempty_iso_of_two_cells {A B C : SchPseudofunctor.{u}} (f g : A ⟶ B)
    (ι : B ⟶ C) (hff : ∀ S : LocallyDiscrete Scheme.{u}ᵒᵖ, (ι.app S).toFunctor.FullyFaithful)
    {k : A ⟶ C}
    (c₁ : @Iso (A ⟶ C) Pseudofunctor.StrongTrans.homCategory (f.vcomp ι) k)
    (c₂ : @Iso (A ⟶ C) Pseudofunctor.StrongTrans.homCategory (g.vcomp ι) k) :
    Nonempty (@Iso (A ⟶ B) Pseudofunctor.StrongTrans.homCategory f g) :=
  cancel_fullyFaithful_iso f g ι hff
    (@Iso.trans (A ⟶ C) Pseudofunctor.StrongTrans.homCategory _ _ _ c₁
      (@Iso.symm (A ⟶ C) Pseudofunctor.StrongTrans.homCategory _ _ c₂))

/-- The first projection `Z ×_Y Y' ⟶ Z` is fully faithful on fibres when `Y' ⟶ Y` is a closed
immersion. -/
private theorem twoFibreProductFst_fullyFaithful {B : Scheme.{u}} {Y' Y Z : StackOver B}
    (i : StackOver.Hom Y' Y) (g : StackOver.Hom Z Y) (hi : IsClosedImmersion i.left)
    (S : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    Nonempty (((StackOver.twoFibreProductFst g i).left.app S).toFunctor.FullyFaithful) := by
  obtain ⟨hf, hF⟩ := isClosedImmersion_fibrewise_fullyFaithful i.left hi S.as.unop
  obtain ⟨h₁, h₂⟩ := twoFiberProduct_pi1_fullyFaithful (g.left.app S).toFunctor
    (i.left.app S).toFunctor (@Functor.FullyFaithful.ofFullyFaithful _ _ _ _ _ hF hf)
  exact ⟨@Functor.FullyFaithful.ofFullyFaithful _ _ _ _ _ h₁ h₂⟩

/-- For `p : Z₁ ⟶ Z` proper, flat and of pure relative dimension, one morphism of the base
changes along `Y' ⟶ Y` is proper, flat, and satisfies both the proper law and the flat law of the
refined Gysin pullback. -/
theorem refinedGysin_proper_flat {K : Type u} [Field K]
    {Y' Y Z Z₁ : StackOver (Spec (CommRingCat.of K))}
    (hY' : IsSeparatedDMFiniteType Y') (hY : IsSeparatedDMFiniteType Y)
    (hZ : IsSeparatedDMFiniteType Z) (hZ₁ : IsSeparatedDMFiniteType Z₁)
    (i : StackOver.Hom Y' Y) (g : StackOver.Hom Z Y) (d : ℕ)
    (hi : IsStackRegularClosedImmersionOfCodimension d i.left)
    (p : StackOver.Hom Z₁ Z) (g₁ : StackOver.Hom Z₁ Y)
    (hg₁ : g₁ = (show Z₁.toOver ⟶ Y.toOver from p ≫ g))
    (hW : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g i))
    (hW₁ : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g₁ i))
    (hp : IsProperMorphismDMStacks hZ₁ hZ p) (hf : IsFlatMorphismDMStacks p.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks p.left n) (a b : ℤ) :
    ∃ (q : StackOver.Hom (StackOver.twoFibreProduct g₁ i) (StackOver.twoFibreProduct g i))
      (hq : IsProperMorphismDMStacks hW₁ hW q) (hqf : IsFlatMorphismDMStacks q.left)
      (hqn : IsPureRelativeDimensionDMStacks q.left n),
      IsTwoCartesian q.left (StackOver.twoFibreProductFst g₁ i).left
        (StackOver.twoFibreProductFst g i).left p.left ∧
      (∀ x : rationalChowGroup Z₁.X a,
        refinedGysin hY' hY hZ i g d hi a (chowProperPushforward K a hZ₁ hZ p hp x) =
          chowProperPushforward K (a - (d : ℤ)) hW₁ hW q hq
            (refinedGysin hY' hY hZ₁ i g₁ d hi a x)) ∧
      ∀ x : rationalChowGroup Z.X b,
        refinedGysin hY' hY hZ₁ i g₁ d hi (b + (n : ℤ))
            (rationalChowFlatPullback hZ₁ hZ p hf n hn b x) =
          rationalChowReindex (show b - (d : ℤ) + n = b + n - d by omega)
            (rationalChowFlatPullback hW₁ hW q hqf n hqn (b - (d : ℤ))
              (refinedGysin hY' hY hZ i g d hi b x)) := by
  subst hg₁
  obtain ⟨q₁, hq₁, sq₁, h₁⟩ := refinedGysin_proper hY' hY hZ hZ₁ i g d hi p hp a
  obtain ⟨q₂, hq₂, hn₂, sq₂, h₂⟩ := refinedGysin_flat hY' hY hZ hZ₁ i g d hi p hf n hn b
  obtain ⟨c₁⟩ := sq₁.twoCell
  obtain ⟨c₂⟩ := sq₂.twoCell
  obtain ⟨σ⟩ := nonempty_iso_of_two_cells q₁.left q₂.left (StackOver.twoFibreProductFst g i).left
    (fun S => (twoFibreProductFst_fullyFaithful i g
      ((isStackRegularClosedImmersionOfCodimension_iff d i.left).mp hi).1 S).some) c₁ c₂
  have hq : IsProperMorphismDMStacks hW₁ hW q₂ := dmStacks_iso_transfer_proper hW₁ hW σ hq₁
  refine ⟨q₂, hq, hq₂, hn₂, sq₂, fun x => ?_, fun x => LinearMap.congr_fun h₂ x⟩
  exact (LinearMap.congr_fun h₁ x).trans (LinearMap.congr_fun
    (chowProperPushforward_iso_congr hW₁ hW (a - (d : ℤ)) q₁ q₂ hq₁ hq ⟨σ⟩) _)

end HodgeAtoms.Stack
