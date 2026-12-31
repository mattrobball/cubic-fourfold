module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.refined_gysin.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.bundle_comparison
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.open_complement
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.zero_fibre
import HodgeAtoms.Nodes.«def».chow.refined_gysin_proper_public.open_square
import HodgeAtoms.Nodes.«def».chow.refined_gysin_proper_public.proper_base_change
import HodgeAtoms.Nodes.«def».chow.refined_gysin_proper_public.specialization_push
import HodgeAtoms.Nodes.«def».chow.refined_gysin_proper_public.virtual_pullback_push
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.twoFibreProductBaseChange.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Refined Gysin commutes with proper pushforward on test stacks. -/
@[blueprint "refined_gysin_proper"]
theorem refinedGysin_proper {K : Type u} [Field K]
    {Y' Y Z Z₁ : StackOver (Spec (CommRingCat.of K))}
    (hY' : IsSeparatedDMFiniteType Y') (hY : IsSeparatedDMFiniteType Y)
    (hZ : IsSeparatedDMFiniteType Z) (hZ₁ : IsSeparatedDMFiniteType Z₁)
    (i : StackOver.Hom Y' Y) (g : StackOver.Hom Z Y) (d : ℕ)
    (hi : IsStackRegularClosedImmersionOfCodimension d i.left)
    (p : StackOver.Hom Z₁ Z) (hp : IsProperMorphismDMStacks hZ₁ hZ p) (a : ℤ) :
    let g₁ : StackOver.Hom Z₁ Y := (show Z₁.toOver ⟶ Y.toOver from p ≫ g)
    let W := StackOver.twoFibreProduct g i
    let W₁ := StackOver.twoFibreProduct g₁ i
    let hW := twoFibreProduct_dmFiniteType hY' hY hZ i g
    let hW₁ := twoFibreProduct_dmFiniteType hY' hY hZ₁ i g₁
    ∃ (q : StackOver.Hom W₁ W) (hq : IsProperMorphismDMStacks hW₁ hW q),
      IsTwoCartesian q.left (StackOver.twoFibreProductFst g₁ i).left
        (StackOver.twoFibreProductFst g i).left p.left ∧
      (refinedGysin hY' hY hZ i g d hi a).comp
          (chowProperPushforward K a hZ₁ hZ p hp) =
        (chowProperPushforward K (a - (d : ℤ)) hW₁ hW q hq).comp
          (refinedGysin hY' hY hZ₁ i g₁ d hi a) := by
  dsimp only
  let g₁ : StackOver.Hom Z₁ Y := (show Z₁.toOver ⟶ Y.toOver from p ≫ g)
  let hW := twoFibreProduct_dmFiniteType hY' hY hZ i g
  let hW₁ := twoFibreProduct_dmFiniteType hY' hY hZ₁ i g₁
  let θ : @Iso (Z₁.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (p.left.vcomp g.left) g₁.left := eqToIso rfl
  let q := StackOver.twoFibreProductBaseChange g₁ g i p θ
  have hsq : IsTwoCartesian q.left (StackOver.twoFibreProductFst g₁ i).left
      (StackOver.twoFibreProductFst g i).left p.left :=
    (StackOver.twoFibreProductBaseChange_isTwoCartesian g₁ g i p θ).1
  have hq : IsProperMorphismDMStacks hW₁ hW q :=
    isProperMorphismDMStacks_of_isTwoCartesian hZ₁ hZ hW₁ hW hp (isTwoCartesian_swap hsq)
  obtain ⟨F, hF⟩ := refinedGysin_eq_gysin hY' hY hZ i g d hi
  obtain ⟨F₁, hF₁⟩ := refinedGysin_eq_gysin hY' hY hZ₁ i g₁ d hi
  obtain ⟨m, hpar, hmP, -, hmprop, -⟩ := stackDeformation_baseChange p q hsq F.deformation
    F₁.deformation hZ hZ₁ F.deformationFinite F₁.deformationFinite
  have hm := hmprop hp
  obtain ⟨c, hcsq⟩ := exists_zero_fibre_map F.deformation F₁.deformation m hpar
  obtain ⟨o, ho⟩ := exists_openComplement_map_deformation F.deformation F₁.deformation m hpar
  have hoP := isTwoCartesian_openProjection F.deformation F₁.deformation F.openProduct
    F₁.openProduct hpar hmP ho.twoCell
  have hc : IsProperMorphismDMStacks F₁.coneFinite F.coneFinite c :=
    isProperMorphismDMStacks_of_closedSubstacks F₁.deformationFinite F.deformationFinite m hm
      F₁.deformation.zero F.deformation.zero F₁.coneFinite F.coneFinite c hcsq.twoCell
  obtain ⟨u, hu, hue⟩ := exists_bundle_comparison_of_cell hY' hY hZ₁ i i ⟨Iso.refl _⟩ g d p g₁
    ⟨Iso.refl _⟩ F F₁ q hsq m hpar hmP c hcsq
  refine ⟨q, hq, hsq, ?_⟩
  rw [hF, hF₁]
  exact normalConeBundleVirtualPullback_properPushforward d F.toNormalConeEmbeddingInBundle
    F₁.toNormalConeEmbeddingInBundle p hp q hq c hc
    (fun k x => stackDeformationSpecialization_properPushforward F.deformation F₁.deformation hZ hZ₁
      F.deformationFinite F₁.deformationFinite F.parameterFlat F₁.parameterFlat F.openFlat F.openDim
      F₁.openFlat F₁.openDim F.coneFinite F₁.coneFinite p hp m hm hpar c hc hcsq o ho hoP k x)
    u hu hue a

end HodgeAtoms.Stack
