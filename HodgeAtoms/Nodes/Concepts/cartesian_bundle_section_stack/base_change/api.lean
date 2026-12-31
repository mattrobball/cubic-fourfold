module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cartesian_bundle_section_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.total_stack_presheaf_base_change_map
import all HodgeAtoms.Nodes.Concepts.cartesian_bundle_section_stack

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Base change for the total stack of a section presheaf: a section-presheaf isomorphism
along `p` gives the total-stack map and a 2-Cartesian square with the two projections. -/
theorem cartesianBundleSectionStack_baseChangeSquareAt
    {Y X : StackInGroupoids.{u}} (p : StackInGroupoids.Hom Y X)
    (N : Sheaf ((Pseudofunctor.CoGrothendieck.forget Y.toSchPseudofunctor).restrictedTopology
      Scheme.fppfTopology) AddCommGrpCat.{u})
    (M : Sheaf ((Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).restrictedTopology
      Scheme.fppfTopology) AddCommGrpCat.{u})
    (α : (N.obj ⋙ CategoryTheory.forget AddCommGrpCat) ≅
      (Pseudofunctor.CoGrothendieck.map p).op ⋙
        (M.obj ⋙ CategoryTheory.forget AddCommGrpCat)) :
    ∃ (L : (cartesianBundleSectionStack Y N).1.toSchPseudofunctor ⟶
          (cartesianBundleSectionStack X M).1.toSchPseudofunctor)
      (h : L ≫ (cartesianBundleSectionStack X M).2.1 =
          (cartesianBundleSectionStack Y N).2.1 ≫ p)
      (sq : TwoCartesianSquareAt (cartesianBundleSectionStack X M).2.1 p L
          (cartesianBundleSectionStack Y N).2.1),
      sq.comm = eqToIso h := by
  obtain ⟨L, h, sq, -, hcomm⟩ :=
    totalStackPresheafBaseChangeSquareAt_eqMap_comm_eqToIso p Y.isGroupoid X.isGroupoid
      (N.obj ⋙ CategoryTheory.forget AddCommGrpCat)
      (M.obj ⋙ CategoryTheory.forget AddCommGrpCat) α
  exact ⟨L, h, sq, hcomm⟩

end HodgeAtoms.Stack
