module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.is_two_cartesian_equiv_two_fibre_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.def.qrr_flow.grr.gysin_transport

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

universe u
namespace HodgeAtoms
open Stack
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X

/-- A presentation of the centre over a flat chart presents a proper map
to the original centre, compatible with both projections and refined Gysin. -/
@[blueprint "HodgeAtoms.qrrFlowGRRScheme_tau"]
theorem qrrFlowGRRScheme_tau {K : Type u} [Field K]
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
    (hi₁ : IsStackRegularClosedImmersionOfCodimension d i₁.left)
    {T : StackOver (Spec (CommRingCat.of K))} (hT : IsSeparatedDMFiniteType T)
    (b : StackOver.Hom T Z) (c : StackOver.Hom T Y₁')
    (sq : IsTwoCartesian b.left c.left g₁.left i₁.left) :
    let W := StackOver.twoFibreProduct g i
    let W₁ := StackOver.twoFibreProduct g₁ i₁
    let hW := twoFibreProduct_dmFiniteType hY' hY hZ i g
    let hW₁ := twoFibreProduct_dmFiniteType hY₁' hY₁ hZ i₁ g₁
    ∃ (τ : StackOver.Hom T W) (hτ : IsProperMorphismDMStacks hT hW τ)
      (σ : StackOver.Hom T W₁) (hσ : IsProperMorphismDMStacks hT hW₁ σ),
      σ.left.IsFiberwiseEquiv ∧
      Nonempty ((show St[T.X] ⟶ St[Z.X] from σ.left.vcomp (StackOver.twoFibreProductFst g₁ i₁).left) ≅ b.left) ∧
      Nonempty ((show St[T.X] ⟶ St[Y₁'.X] from σ.left.vcomp (StackOver.twoFibreProductSnd g₁ i₁).left) ≅ c.left) ∧
      Nonempty ((show St[T.X] ⟶ St[Z.X] from τ.left.vcomp (StackOver.twoFibreProductFst g i).left) ≅ b.left) ∧
      Nonempty ((show St[T.X] ⟶ St[Y'.X] from τ.left.vcomp (StackOver.twoFibreProductSnd g i).left) ≅
        c.left.vcomp v'.left) ∧
      ∀ m z w, chowProperPushforward K (m - (d : ℤ)) hT hW₁ σ hσ w =
        refinedGysin hY₁' hY₁ hZ i₁ g₁ d hi₁ m z →
        chowProperPushforward K (m - (d : ℤ)) hT hW τ hτ w = refinedGysin hY' hY hZ i g d hi m z := by
  intro W W₁ hW hW₁
  obtain ⟨σ,hse,⟨es⟩,⟨ef⟩⟩ := isTwoCartesian_equiv_twoFibreProduct i₁ g₁ c b sq
  have hσ := (equiv_isProper_flat_pureDimensionZero hT hW₁ σ hse).1
  obtain ⟨q,hq,⟨qf⟩,⟨qs⟩,he⟩ := refinedGysin_transport_chart hY' hY hY₁' hY₁ hZ i i₁ g g₁ d
    v v' hv hbase hg hi hi₁
  let τ : StackOver.Hom T W := (show T.toOver ⟶ W.toOver from σ ≫ q)
  have hτ := dmStackProperComposition hT hW₁ hW σ q hσ hq
  let l : St[T.X] ⟶ St[W₁.X] := σ.left
  let r : St[W₁.X] ⟶ St[W.X] := q.left
  refine ⟨τ,hτ,σ,hσ,hse,⟨ef⟩,⟨es⟩,⟨?_⟩,⟨?_⟩,?_⟩
  · exact (α_ l r (StackOver.twoFibreProductFst g i).left) ≪≫ whiskerLeftIso l qf ≪≫ ef
  · exact (α_ l r (StackOver.twoFibreProductSnd g i).left) ≪≫ whiskerLeftIso l qs ≪≫
      (α_ l (StackOver.twoFibreProductSnd g₁ i₁).left v'.left).symm ≪≫
      whiskerRightIso (B := SchPseudofunctor.{u}) es v'.left
  intro m z w hw
  exact (DFunLike.congr_fun (chowProperPushforward_comp K _ hT hW₁ hW σ q hσ hq).2 w).trans
    ((congrArg (chowProperPushforward K _ hW₁ hW q hq) hw).trans (he m z))

end HodgeAtoms
