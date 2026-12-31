module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_module_has_rank_one_is_invertible
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_dm
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_finite_type
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_separated
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Dual
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.taut_twisting_etale_iso_dual_pullback.stack_tautological_inclusion_is_iso_of_rank_one
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.taut_twisting_etale_iso_dual_pullback.stack_finite_locally_free_to_etale_dual_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_dual_to_etale_of_carrier_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For a rank-one Cartesian module over a field, the étale restriction of the tautological
twisting line on its projective bundle is isomorphic to the transported dual of the pullback of
the associated étale line: in rank one the tautological inclusion `𝒪(-1) ⟶ p^*F` is an
isomorphism, and dualizing gives `𝒪(1) ≅ (p^*F)^∨`. -/
@[blueprint "taut_twisting_etale_iso_dual_pullback"]
theorem tautTwisting_etale_iso_dual_pullback
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = 1)
    (taut : StackTautologicalLineSubbundle Y hY.1 F hF) :
    let O1_et := stackFiniteLocallyFree_toEtale taut.twisting
    let P := stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY.1 F 1 hF)
    let hP : IsDeligneMumford P.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack P ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack P :=
      ⟨stackProjectiveBundle_isDeligneMumford hY.1 _ _,
        stackProjectiveBundle_isSeparated hY.1 hY.2.1 _ _,
        stackProjectiveBundle_isFiniteType hY.1 hY.2.2 _ _⟩
    let Lp := rationalSectionPullbackTarget
      (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY.1 F 1 hF)).left hP.1 hY.1
      (stackFiniteLocallyFree_toEtale F)
    let toCommP := SheafOfModules.restrictScalars.{u + 1}
      (structureSheafComparison P.X).hom
    let fromCommP := SheafOfModules.restrictScalars.{u + 1}
      (structureSheafComparison P.X).inv
    let Dp := fromCommP.obj (SheafOfModules.dual.{u + 1} (toCommP.obj Lp))
    Nonempty (O1_et ≅ Dp) := by
  intro O1_et P hP Lp toCommP fromCommP Dp
  let p := (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F)
    (stackFiniteLocallyFree_toEtale_hasRank hY.1 F 1 hF)).left
  let M₀ := tautologicalLineModule Y hY.1 (stackFiniteLocallyFree_toEtale F)
    (stackFiniteLocallyFree_toEtale_hasRank hY.1 F 1 hF)
  let M₁ := stackFiniteLocallyFree_pullback p F
  have : IsIso (stackTautologicalInclusion Y hY.1 F hF) :=
    stackTautologicalInclusion_isIso_of_rank_one Y hY.1 F hF
  have e₁ : O1_et ≅ stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual M₀) :=
    eqToIso (congrArg stackFiniteLocallyFree_toEtale taut.twisting_eq)
  obtain ⟨e₂⟩ := stackFiniteLocallyFree_dual_toEtale_of_carrier_iso
    (asIso (stackTautologicalInclusion Y hY.1 F hF))
  have hM₁ : ∀ (y : P.X.toSchPseudofunctor.CoGrothendieck) (t : y.base),
      (M₁.pullback y).rank t = 1 :=
    fun y t => hF ((Pseudofunctor.CoGrothendieck.map p).obj y) t
  obtain ⟨e₃⟩ := stackFiniteLocallyFree_toEtale_dual_iso hP.1 M₁ hM₁
  obtain ⟨e₄⟩ := stackFiniteLocallyFree_toEtale_pullback_iso p hY.1 hP.1 F
  have e₅ : fromCommP.obj (SheafOfModules.dual.{u + 1}
        (toCommP.obj (stackFiniteLocallyFree_toEtale M₁))) ≅ Dp :=
    fromCommP.mapIso (SheafOfModules.dualIso (toCommP.mapIso e₄)).symm
  exact ⟨e₁ ≪≫ e₂ ≪≫ e₃ ≪≫ e₅⟩

end HodgeAtoms.Stack
