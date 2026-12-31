module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_dm
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_finite_type
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_separated
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_projective_bundle_pullback_map_cartesian_exists_modules
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.total_stack_presheaf_base_change_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_pullback_sections_iso
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Commutativity with projections between over-category objects gives the over-base triangle. -/
@[blueprint "stack_projective_bundle_pullback_over_base_comm"]
private theorem overBase_triangle
    {C : Type*} [Category C] {S : C} {A B X Y : Over S}
    (p : A ⟶ X) (p' : B ⟶ Y) (u : Y ⟶ X)
    (L : B.left ⟶ A.left)
    (hL : L ≫ p.left = p'.left ≫ u.left) :
    L ≫ A.hom = B.hom := by
  calc
    L ≫ A.hom = L ≫ (p.left ≫ X.hom) := congrArg (L ≫ ·) (Over.w p).symm
    _ = (L ≫ p.left) ≫ X.hom := (Category.assoc L p.left X.hom).symm
    _ = (p'.left ≫ u.left) ≫ X.hom := congrArg (· ≫ X.hom) hL
    _ = p'.left ≫ (u.left ≫ X.hom) := Category.assoc p'.left u.left X.hom
    _ = p'.left ≫ Y.hom := congrArg (p'.left ≫ ·) (Over.w u)
    _ = B.hom := Over.w p'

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
omit hu in
private theorem exists_pullbackMap_cartesian :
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
    let P' := (stackProjectiveBundleStack Y' hY'.1 uF_et huF_et)
    let p' := (stackProjectiveBundleProj Y' hY'.1 uF_et huF_et)
    ∃ (uP : StackOver.Hom P' P),
      IsTwoCartesian uP.left p'.left p.left u.left ∧
      uP.left = totalStackPresheafBaseChangeMap u.left
        (stackProjectiveBundleSections hY'.1 uF_et huF_et)
        (stackProjectiveBundleSections hY.1 F_et hF_et)
        (projectiveBundleNativePullbackSections_isoData Y Y' hY.1 hY'.1 u F hF).hom := by
  intro uF huF F_et hF_et uF_et huF_et P p P' p'
  let α := projectiveBundleNativePullbackSections_isoData Y Y' hY.1 hY'.1 u F hF
  obtain ⟨L, hL, hLeq, sq, hA, hfst, hsnd⟩ := totalStackPresheafBaseChangeSquare_eqMap u.left
    Y'.X.isGroupoid Y.X.isGroupoid (stackProjectiveBundleSections hY'.1 uF_et huF_et)
    (stackProjectiveBundleSections hY.1 F_et hF_et) α
  let uP : StackOver.Hom P' P := Over.homMk L
    (overBase_triangle p p' u L hL)
  exact ⟨uP, ⟨sq, hA, hfst, hsnd⟩, hLeq⟩

/-- Projective-bundle base change admits a 2-Cartesian square identifying
the pullback of the tautological inclusion with the new tautological inclusion. -/
@[blueprint "stackProjectiveBundle_pullbackMap_cartesian_exists"]
theorem stackProjectiveBundle_pullbackMap_cartesian_exists :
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
    let P' := (stackProjectiveBundleStack Y' hY'.1 uF_et huF_et)
    let p' := (stackProjectiveBundleProj Y' hY'.1 uF_et huF_et)
    let taut := stackTautologicalLineSubbundle Y hY.1 F hF
    let taut' := stackTautologicalLineSubbundle Y' hY'.1 uF huF
    ∃ (uP : StackOver.Hom P' P),
      IsTwoCartesian uP.left p'.left p.left u.left ∧
      ∃ (e : (stackFiniteLocallyFree_pullback uP.left taut.line).carrier ≅ taut'.line.carrier)
        (a : (stackFiniteLocallyFree_pullback uP.left
          (stackFiniteLocallyFree_pullback p.left F)).carrier ≅
          (stackFiniteLocallyFree_pullback p'.left uF).carrier),
        stackFiniteLocallyFree_pullbackMap uP.left taut.inclusion ≫ a.hom =
          e.hom ≫ taut'.inclusion := by
  obtain ⟨uP, hCart, hcan⟩ :=
    exists_pullbackMap_cartesian Y hY Y' hY' u F hF
  obtain ⟨e, a, heq⟩ :=
    stackProjectiveBundle_pullbackMap_cartesian_exists_modules Y hY Y' hY' u hu F hF
      uP hCart hcan
  exact ⟨uP, hCart, e, a, heq⟩

end HodgeAtoms.Stack
