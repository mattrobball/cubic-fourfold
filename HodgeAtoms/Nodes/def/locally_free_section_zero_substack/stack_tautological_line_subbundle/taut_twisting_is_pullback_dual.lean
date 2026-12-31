module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_module_has_rank_one_is_invertible
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_dm
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_finite_type
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_separated
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_iter_dual
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.isInvertible_transported_dual
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.taut_twisting_etale_iso_dual_pullback
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.sheaf_of_modules_is_invertible_restrict_scalars_of_is_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Dual

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For a rank-one Cartesian module over a field, the first Chern iterates of the tautological
twisting line on its projective bundle are the signed first Chern iterates of the pullback of the
associated étale line; the tautological line is isomorphic to the signed dual witness. -/
@[blueprint "taut_twisting_is_pullback_dual"]
theorem tautTwisting_is_pullback_dual
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = 1) :
    let F_et := stackFiniteLocallyFree_toEtale F
    let hF_et := stackFiniteLocallyFree_toEtale_hasRank hY.1 F 1 hF
    let P := (stackProjectiveBundleStack Y hY.1 F_et hF_et)
    let p := (stackProjectiveBundleProj Y hY.1 F_et hF_et)
    let hP : IsDeligneMumford P.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack P ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack P :=
      ⟨stackProjectiveBundle_isDeligneMumford hY.1 F_et hF_et,
        stackProjectiveBundle_isSeparated hY.1 hY.2.1 F_et hF_et,
        stackProjectiveBundle_isFiniteType hY.1 hY.2.2 F_et hF_et⟩
    let taut := stackTautologicalLineSubbundle Y hY.1 F hF
    let O1_et := stackFiniteLocallyFree_toEtale taut.twisting
    let Lp := rationalSectionPullbackTarget p.left hP.1 hY.1 F_et
    ∃ (L' : SheafOfModules.{u + 1} (structureSheaf P.X.toSchPseudofunctor))
      (h' : TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf P.X.toSchPseudofunctor) L'),
      Nonempty (O1_et ≅ L') ∧
      ∀ (e : ℕ) (m : ℤ) (γ : rationalChowGroup P.X m),
        @firstChernChowOperationIter K _ P hP L' h' e m γ =
          ((-1 : ℚ) ^ e) • @firstChernChowOperationIter K _ P hP Lp
            (isInvertible_rationalSectionPullbackTarget p.left hP.1 hY.1 F_et
              (etaleModuleHasRank_one_isInvertible F_et hF_et)) e m γ := by
  obtain ⟨eB⟩ := tautTwisting_etale_iso_dual_pullback Y hY F hF
    (stackTautologicalLineSubbundle Y hY.1 F hF)
  have hLp := isInvertible_rationalSectionPullbackTarget
    (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY.1 F 1 hF)).left
    (stackProjectiveBundle_isDeligneMumford hY.1 _ _) hY.1 _
    (etaleModuleHasRank_one_isInvertible _
      (stackFiniteLocallyFree_toEtale_hasRank hY.1 F 1 hF))
  refine ⟨_, ?_, ⟨eB⟩, ?_⟩
  · exact @isInvertible_transportedDualEtale
      (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY.1 F 1 hF)).X
      (stackProjectiveBundle_isDeligneMumford hY.1 _ _) _ hLp
  · intro e m γ
    exact @firstChernChowOperationIter_dual _ _ _ _ _ hLp e m γ

end HodgeAtoms.Stack
