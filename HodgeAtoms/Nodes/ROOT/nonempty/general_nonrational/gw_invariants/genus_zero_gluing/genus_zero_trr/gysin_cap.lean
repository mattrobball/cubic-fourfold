module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_first_chern
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_ofTrans.api
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack

/-- Refined pullback commutes with caps for arbitrary invertible étale modules
identified after pullback to the matching stack. -/
@[blueprint "HodgeAtoms.trrGysin_cap"]
theorem trrGysin_cap {K : Type} [Field K]
    {Y' Y Z : StackOver (Spec (CommRingCat.of K))}
    (hY' : IsSeparatedDMFiniteType Y') (hY : IsSeparatedDMFiniteType Y)
    (hZ : IsSeparatedDMFiniteType Z) (i : StackOver.Hom Y' Y) (g : StackOver.Hom Z Y)
    (d : ℕ) (hi : IsStackRegularClosedImmersionOfCodimension d i.left)
    (hW : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g i))
    (L : SheafOfModules.{1} (structureSheaf Z.X.toSchPseudofunctor))
    (N : SheafOfModules.{1} (structureSheaf (StackOver.twoFibreProduct g i).X.toSchPseudofunctor))
    [hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Z.X.toSchPseudofunctor) L]
    [hN : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf (StackOver.twoFibreProduct g i).X.toSchPseudofunctor) N]
    (e : N ≅ rationalSectionPullbackTarget (StackOver.twoFibreProductFst g i).left hW.1 hZ.1 L)
    {a b c : ℤ} (ha : a - 1 = b) (hc : a - (d : ℤ) - 1 = c) (hbc : b - (d : ℤ) = c)
    (x : rationalChowGroup Z.X a) :
    rationalChowReindex hbc (refinedGysin hY' hY hZ i g d hi b (rationalChowReindex ha
        (firstChernChowOperation Z hZ L a x))) =
      rationalChowReindex hc (firstChernChowOperation (StackOver.twoFibreProduct g i) hW
        N (a - (d : ℤ)) (refinedGysin hY' hY hZ i g d hi a x)) := by
  let f := (StackOver.twoFibreProductFst g i).left
  obtain ⟨M, hr, ⟨u⟩⟩ := stackFiniteLocallyFree_ofEtale_rank_one hZ.1 L
  let v := rationalSectionPullbackTarget_mapIso f hW.1 hZ.1 u.symm
  let w := Classical.choice (stackFiniteLocallyFree_toEtale_pullback_iso f hZ.1 hW.1 M)
  let t := e ≪≫ v ≪≫ w
  have hM := TauCeti.SheafOfModules.IsInvertible.of_iso u.symm
  have ht := TauCeti.SheafOfModules.IsInvertible.of_iso t
  rw [firstChernChowOperation_iso Z hZ _ _ u.symm a,
    firstChernChowOperation_iso _ hW _ _ t (a - (d : ℤ))]
  exact @refinedGysin_firstChern K _ Y' Y Z hY' hY hZ i g d hi hW M hr hM ht a b c ha hc hbc x

end HodgeAtoms
