module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.def.chow.equivariant_chow_restriction_exists.centre
import HodgeAtoms.Nodes.def.chow.refined_gysin_segre.degree_transport
import HodgeAtoms.Nodes.def.chow.refined_gysin_proper_public.proper_base_change
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.def.chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_identity_public.dmStackProperIdentity
import HodgeAtoms.Nodes.def.qrr_flow.grr.gysin_chart

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

universe u
namespace HodgeAtoms.Stack

local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X

/-- The map of centres induced by a flat chart preserves the refined Gysin class on a fixed test. -/
@[blueprint "HodgeAtoms.Stack.refinedGysin_transport_chart"]
theorem refinedGysin_transport_chart {K : Type u} [Field K]
    {Y' Y Z Y₁' Y₁ : StackOver (Spec (CommRingCat.of K))}
    (hY' : IsSeparatedDMFiniteType Y') (hY : IsSeparatedDMFiniteType Y)
    (hY₁' : IsSeparatedDMFiniteType Y₁') (hY₁ : IsSeparatedDMFiniteType Y₁)
    (hZ : IsSeparatedDMFiniteType Z)
    (i : StackOver.Hom Y' Y) (i₁ : StackOver.Hom Y₁' Y₁)
    (g : StackOver.Hom Z Y) (g₁ : StackOver.Hom Z Y₁) (d : ℕ)
    (v : StackOver.Hom Y₁ Y) (v' : StackOver.Hom Y₁' Y')
    (hv : IsFlatMorphismDMStacks v.left)
    (hbase : IsTwoCartesian v'.left i₁.left i.left v.left)
    (hg : Nonempty ((show St[Z.X] ⟶ St[Y.X] from g.left) ≅ g₁.left.vcomp v.left))
    (hi : IsStackRegularClosedImmersionOfCodimension d i.left)
    (hi₁ : IsStackRegularClosedImmersionOfCodimension d i₁.left) :
    let W := StackOver.twoFibreProduct g i
    let W₁ := StackOver.twoFibreProduct g₁ i₁
    let hW := twoFibreProduct_dmFiniteType hY' hY hZ i g
    let hW₁ := twoFibreProduct_dmFiniteType hY₁' hY₁ hZ i₁ g₁
    ∃ (q : StackOver.Hom W₁ W) (hq : IsProperMorphismDMStacks hW₁ hW q),
      Nonempty ((show St[W₁.X] ⟶ St[Z.X] from q.left.vcomp (StackOver.twoFibreProductFst g i).left) ≅
        (StackOver.twoFibreProductFst g₁ i₁).left) ∧
      Nonempty ((show St[W₁.X] ⟶ St[Y'.X] from q.left.vcomp (StackOver.twoFibreProductSnd g i).left) ≅
        (StackOver.twoFibreProductSnd g₁ i₁).left.vcomp v'.left) ∧
      ∀ m z, chowProperPushforward K (m - (d : ℤ)) hW₁ hW q hq
        (refinedGysin hY₁' hY₁ hZ i₁ g₁ d hi₁ m z) = refinedGysin hY' hY hZ i g d hi m z := by
  intro W W₁ hW hW₁
  let p : StackOver.Hom Z Z := 𝟙 Z.toOver
  have hp := dmStackProperIdentity Z hZ
  have hf := (rationalChowFlatPullback_id Z hZ).choose
  let g₀ : St[Z.X] ⟶ St[Y.X] := g.left
  have e : Nonempty ((show St[Z.X] ⟶ St[Y.X] from g₁.left.vcomp v.left) ≅ p.left.vcomp g.left) :=
    ⟨hg.some.symm ≪≫ (λ_ g₀).symm⟩
  obtain ⟨q,hsq,hsnd⟩ := exists_cartesian_change_of_centre i i₁ g g₁ p v v' hbase e
  have hq : IsProperMorphismDMStacks hW₁ hW q :=
    isProperMorphismDMStacks_of_isTwoCartesian hZ hZ hW₁ hW hp (isTwoCartesian_swap hsq)
  let f : St[W₁.X] ⟶ St[Z.X] := (StackOver.twoFibreProductFst g₁ i₁).left
  refine ⟨q,hq,⟨hsq.twoCell.some ≪≫ ρ_ f⟩,⟨hsnd.some.symm⟩,?_⟩
  intro m z
  have he := refinedGysin_proper_flat_chart hY' hY hY₁' hY₁ hZ hZ i i₁ g g₁ d p q
    v v' hv hbase e hsq hsnd hi hi₁ hp hf hq m
  rw [(chowProperPushforward_id K m hZ).2] at he
  exact DFunLike.congr_fun he.symm z

end HodgeAtoms.Stack
