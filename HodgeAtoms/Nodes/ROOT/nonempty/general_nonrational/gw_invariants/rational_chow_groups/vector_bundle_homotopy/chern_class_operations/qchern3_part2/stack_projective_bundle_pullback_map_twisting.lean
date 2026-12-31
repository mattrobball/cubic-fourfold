module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_dm
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_finite_type
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_separated
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_pullback_dual_to_etale_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_dual_to_etale_of_carrier_iso
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {K : Type u} [Field K]
  (Y : StackOver (Spec (CommRingCat.of K)))
  (hY : IsDeligneMumford Y.X ∧
    dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
    dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
  (Y' : StackOver (Spec (CommRingCat.of K)))
  (hY' : IsDeligneMumford Y'.X ∧
    dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
    dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
  (u : StackOver.Hom Y' Y)
  (hu : IsProperMorphismDMStacks hY' hY u)
  (F : StackFiniteLocallyFreeModule Y.X)
  {ρ : ℕ}
  (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
    (F.pullback x).rank t = ρ)

include hu
/-- A 2-Cartesian map identifying the tautological lines on the big fppf
site also identifies their dual twists under étale module pullback. -/
@[blueprint "stackProjectiveBundle_pullbackMap_twisting"]
theorem stackProjectiveBundle_pullbackMap_twisting :
    let uF := stackFiniteLocallyFree_pullback u.left F
    let huF : ∀ (x : Y'.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (uF.pullback x).rank t = ρ :=
      fun x t => hF ((Pseudofunctor.CoGrothendieck.map u.left).obj x) t
    let F_et := stackFiniteLocallyFree_toEtale F
    let hF_et := stackFiniteLocallyFree_toEtale_hasRank hY.1 F ρ hF
    let uF_et := stackFiniteLocallyFree_toEtale uF
    let huF_et := stackFiniteLocallyFree_toEtale_hasRank hY'.1 uF ρ huF
    let P := (stackProjectiveBundleStack Y hY.1 F_et hF_et)
    let p := (stackProjectiveBundleProj Y hY.1 F_et hF_et)
    let hP : IsDeligneMumford P.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack P ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack P :=
      ⟨stackProjectiveBundle_isDeligneMumford hY.1 F_et hF_et,
        HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 F_et hF_et,
        stackProjectiveBundle_isFiniteType hY.1 hY.2.2 F_et hF_et⟩
    let P' := (stackProjectiveBundleStack Y' hY'.1 uF_et huF_et)
    let p' := (stackProjectiveBundleProj Y' hY'.1 uF_et huF_et)
    let hP' : IsDeligneMumford P'.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack P' ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack P' :=
      ⟨stackProjectiveBundle_isDeligneMumford hY'.1 uF_et huF_et,
        HodgeAtoms.stackProjectiveBundle_isSeparated hY'.1 hY'.2.1 uF_et huF_et,
        stackProjectiveBundle_isFiniteType hY'.1 hY'.2.2 uF_et huF_et⟩
    let taut := stackTautologicalLineSubbundle Y hY.1 F hF
    let O1_et := stackFiniteLocallyFree_toEtale taut.twisting
    let taut' := stackTautologicalLineSubbundle Y' hY'.1 uF huF
    let uO1'_et := stackFiniteLocallyFree_toEtale taut'.twisting
    ∀ (uP : StackOver.Hom P' P),
      IsTwoCartesian uP.left p'.left p.left u.left →
      Nonempty ((stackFiniteLocallyFree_pullback uP.left taut.line).carrier ≅
        taut'.line.carrier) →
      Nonempty (rationalSectionPullbackTarget uP.left hP'.1 hP.1 O1_et ≅ uO1'_et) := by
  intro uF huF F_et hF_et uF_et huF_et P p hP P' p' hP' taut O1_et taut' uO1'_et uP hcart he
  obtain ⟨e⟩ := he
  obtain ⟨a⟩ := stackFiniteLocallyFree_toEtale_pullback_iso uP.left hP.1 hP'.1 taut.twisting
  obtain ⟨b⟩ := stackFiniteLocallyFree_pullback_dual_toEtale_iso uP.left taut.line
  obtain ⟨c⟩ := stackFiniteLocallyFree_dual_toEtale_of_carrier_iso e
  exact ⟨a ≪≫ b ≪≫ c⟩

end HodgeAtoms.Stack
