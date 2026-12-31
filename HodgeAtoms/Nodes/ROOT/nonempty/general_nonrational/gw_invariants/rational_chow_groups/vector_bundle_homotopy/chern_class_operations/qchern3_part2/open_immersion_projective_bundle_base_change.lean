module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_module_has_rank_one_is_invertible
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_dm
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_finite_type
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_separated
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
public import Mathlib.Analysis.Normed.Order.Lattice

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.representable_open_immersion_flat_pure_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.first_chern_iter_flat_pullback_zero_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_pullback_sections_tautological_line
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.representable_open_immersion_two_cartesian

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- In a 2-Cartesian square over a representable open immersion, the top pullback
commutes with iterated Chern cap for line modules identified by pullback. -/
@[blueprint "open_immersion_chern_cap_of_twisting_base_change"]
private theorem openImmersionChernCap_of_twistingBaseChange
    {K : Type u} [Field K] {Y Y' P P' : StackOver (Spec (CommRingCat.of K))}
    (g : StackOver.Hom Y' Y) (p : StackOver.Hom P Y) (p' : StackOver.Hom P' Y')
    (hg : representableOpenImmersion Y.X.toSchPseudofunctor Y'.X.toSchPseudofunctor g.left)
    (hP : IsDeligneMumford P.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack P ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack P)
    (hP' : IsDeligneMumford P'.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack P' ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack P')
    (L : SheafOfModules.{u + 1} (structureSheaf P.X.toSchPseudofunctor))
    (L' : SheafOfModules.{u + 1} (structureSheaf P'.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor) L]
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P'.X.toSchPseudofunctor) L']
    (hBase : ∃ gp : StackOver.Hom P' P,
      IsTwoCartesian gp.left p'.left p.left g.left ∧
      Nonempty (rationalSectionPullbackTarget gp.left hP'.1 hP.1 L ≅ L')) :
    ∃ (gp : StackOver.Hom P' P)
      (hgpFlat : IsFlatMorphismDMStacks gp.left)
      (hgpDim : IsPureRelativeDimensionDMStacks gp.left 0)
      (_ : IsTwoCartesian gp.left p'.left p.left g.left),
      ∀ (j : ℕ) (κ κ₀ : ℤ) (hκ : κ = κ₀) (δ : rationalChowGroup P.X κ),
        cast (congrArg (rationalChowGroup P'.X)
            (by omega : κ - (j : ℤ) + ((0 : ℕ) : ℤ) = κ₀ - (j : ℤ)))
          (rationalChowFlatPullback hP' hP gp hgpFlat 0 hgpDim (κ - (j : ℤ))
            (firstChernChowOperationIter P hP L j κ δ)) =
        firstChernChowOperationIter P' hP' L' j κ₀
          (cast (congrArg (rationalChowGroup P'.X) (by omega : κ + ((0 : ℕ) : ℤ) = κ₀))
            (rationalChowFlatPullback hP' hP gp hgpFlat 0 hgpDim κ δ)) := by
  obtain ⟨gp, hsq, ⟨e⟩⟩ := hBase
  have hgpOpen := representableOpenImmersion_of_twoCartesian
    (X := P.X) (X' := P'.X) (Y := Y.X) (Y' := Y'.X) hsq hg
  obtain ⟨hgpFlat, hgpDim⟩ := representableOpenImmersion_flat_pure_zero gp.left hgpOpen
  exact ⟨gp, hgpFlat, hgpDim, hsq,
    firstChernIterFlatPullback_zero_of_iso P P' hP hP' gp hgpFlat hgpDim L L' e⟩

/-- The projective bundle of a pulled-back finite locally free module is the base change of the
projective bundle along a representable open immersion; the base change morphism is flat of pure
relative dimension `0`, and the iterated first Chern operation of the tautological twist
transfers along the induced flat pullback. -/
@[blueprint "open_immersion_projective_bundle_base_change"]
theorem openImmersionProjectiveBundle_baseChange
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X)
    (r : ℕ) (hr : 1 ≤ r)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r)
    (Y' : StackOver (Spec (CommRingCat.of K)))
    (hY' : IsDeligneMumford Y'.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (g : StackOver.Hom Y' Y)
    (hg : representableOpenImmersion Y.X.toSchPseudofunctor Y'.X.toSchPseudofunctor g.left) :
    let F_et := stackFiniteLocallyFree_toEtale F
    let hF_et := stackFiniteLocallyFree_toEtale_hasRank hY.1 F r hF
    let P := (stackProjectiveBundleStack Y hY.1 F_et hF_et)
    let p := (stackProjectiveBundleProj Y hY.1 F_et hF_et)
    let gF := stackFiniteLocallyFree_pullback g.left F
    let hgr : ∀ (x : Y'.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (gF.pullback x).rank t = r :=
      fun x t => hF ((Pseudofunctor.CoGrothendieck.map g.left).obj x) t
    let gF_et := stackFiniteLocallyFree_toEtale gF
    let hgF_et := stackFiniteLocallyFree_toEtale_hasRank hY'.1 gF r hgr
    let P' := (stackProjectiveBundleStack Y' hY'.1 gF_et hgF_et)
    let p' := (stackProjectiveBundleProj Y' hY'.1 gF_et hgF_et)
    let taut := stackTautologicalLineSubbundle Y hY.1 F hF
    let O1 := stackFiniteLocallyFree_toEtale taut.twisting
    let hO1 := stackFiniteLocallyFree_toEtale_hasRank
      (stackProjectiveBundle_isDeligneMumford hY.1 F_et hF_et) taut.twisting 1
      taut.twisting_rank_eq
    let taut' := stackTautologicalLineSubbundle Y' hY'.1 gF hgr
    let O1' := stackFiniteLocallyFree_toEtale taut'.twisting
    let hO1' := stackFiniteLocallyFree_toEtale_hasRank
      (stackProjectiveBundle_isDeligneMumford hY'.1 gF_et hgF_et) taut'.twisting 1
      taut'.twisting_rank_eq
    ∃ (gp : StackOver.Hom P' P)
      (hgpFlat : IsFlatMorphismDMStacks gp.left)
      (hgpDim : IsPureRelativeDimensionDMStacks gp.left 0)
      (hsq : IsTwoCartesian gp.left p'.left p.left g.left),
      let hP : IsDeligneMumford P.X ∧
          dmFiniteTypeProperStacks.IsSeparatedStack P ∧
          dmFiniteTypeProperStacks.IsFiniteTypeStack P :=
        ⟨stackProjectiveBundle_isDeligneMumford hY.1 F_et hF_et,
          HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 F_et hF_et,
          stackProjectiveBundle_isFiniteType hY.1 hY.2.2 F_et hF_et⟩
      let hP' : IsDeligneMumford P'.X ∧
          dmFiniteTypeProperStacks.IsSeparatedStack P' ∧
          dmFiniteTypeProperStacks.IsFiniteTypeStack P' :=
        ⟨stackProjectiveBundle_isDeligneMumford hY'.1 gF_et hgF_et,
          HodgeAtoms.stackProjectiveBundle_isSeparated hY'.1 hY'.2.1 gF_et hgF_et,
          stackProjectiveBundle_isFiniteType hY'.1 hY'.2.2 gF_et hgF_et⟩
      letI : TauCeti.SheafOfModules.IsInvertible
          (R := structureSheaf P.X.toSchPseudofunctor) O1 :=
        etaleModuleHasRank_one_isInvertible O1 hO1
      letI : TauCeti.SheafOfModules.IsInvertible
          (R := structureSheaf P'.X.toSchPseudofunctor) O1' :=
        etaleModuleHasRank_one_isInvertible O1' hO1'
      ∀ (j : ℕ) (κ κ₀ : ℤ) (hκ : κ = κ₀) (δ : rationalChowGroup P.X κ),
        cast (congrArg (rationalChowGroup P'.X)
            (by omega : κ - (j : ℤ) + ((0 : ℕ) : ℤ) = κ₀ - (j : ℤ)))
          (rationalChowFlatPullback hP' hP gp hgpFlat 0 hgpDim (κ - (j : ℤ))
            (firstChernChowOperationIter P hP O1 j κ δ)) =
        firstChernChowOperationIter P' hP' O1' j κ₀
          (cast (congrArg (rationalChowGroup P'.X) (by omega : κ + ((0 : ℕ) : ℤ) = κ₀))
            (rationalChowFlatPullback hP' hP gp hgpFlat 0 hgpDim κ δ)) := by
  intro F_et hF_et P p gF hgr gF_et hgF_et P' p' taut O1 hO1 taut' O1' hO1'
  let hP : IsDeligneMumford P.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack P ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack P :=
    ⟨stackProjectiveBundle_isDeligneMumford hY.1 F_et hF_et,
    HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 F_et hF_et,
    stackProjectiveBundle_isFiniteType hY.1 hY.2.2 F_et hF_et⟩
  let hP' : IsDeligneMumford P'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack P' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack P' :=
    ⟨stackProjectiveBundle_isDeligneMumford hY'.1 gF_et hgF_et,
    HodgeAtoms.stackProjectiveBundle_isSeparated hY'.1 hY'.2.1 gF_et hgF_et,
    stackProjectiveBundle_isFiniteType hY'.1 hY'.2.2 gF_et hgF_et⟩
  have hBase := projectiveBundlePullbackSections_tautologicalLine hY.1 hY'.1 g F hF
    P P' p p' hP.1 hP'.1 O1 O1'
    ⟨rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
  exact @openImmersionChernCap_of_twistingBaseChange K _ Y Y' P P' g p p' hg hP hP' O1 O1'
    (etaleModuleHasRank_one_isInvertible O1 hO1) (etaleModuleHasRank_one_isInvertible O1' hO1')
    hBase

end HodgeAtoms.Stack
