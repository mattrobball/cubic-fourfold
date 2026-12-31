module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cartesian_bundle_section_stack.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import all HodgeAtoms.Nodes.Concepts.cartesian_bundle_section_stack
import all HodgeAtoms.Nodes.Concepts.cartesian_bundle_section_stack.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.total_stack_presheaf_base_change_map

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The total-stack base-change map sends the section of a test point to its image under the
section-presheaf isomorphism, and the resulting square over the projections is 2-Cartesian. -/
@[blueprint "cartesian_bundle_section_stack_base_change_section"]
theorem cartesianBundleSectionStack_baseChangeSquareAt_sec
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
      sq.comm = eqToIso h ∧
      ∀ z : (cartesianBundleSectionStack Y N).1.toSchPseudofunctor.CoGrothendieck,
        ∃ hz : cartesianBundleSectionStack_base M L z =
            (Pseudofunctor.CoGrothendieck.map p).obj
              (cartesianBundleSectionStack_base N (𝟙 _) z),
          cartesianBundleSectionStack_sec M L z =
            (M.obj ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom hz).op
              (α.hom.app (op (cartesianBundleSectionStack_base N (𝟙 _) z))
                (cartesianBundleSectionStack_sec N (𝟙 _) z)) := by
  obtain ⟨L, h, sq, hL, hcomm⟩ :=
    totalStackPresheafBaseChangeSquareAt_eqMap_comm_eqToIso p Y.isGroupoid X.isGroupoid
      (N.obj ⋙ CategoryTheory.forget AddCommGrpCat)
      (M.obj ⋙ CategoryTheory.forget AddCommGrpCat) α
  refine ⟨L, h, sq, hcomm, fun z => ?_⟩
  have hz : cartesianBundleSectionStack_base M L z =
      (Pseudofunctor.CoGrothendieck.map p).obj (cartesianBundleSectionStack_base N (𝟙 _) z) := by
    have h₁ := Pseudofunctor.CoGrothendieck.map_comp_eq L (cartesianBundleSectionStack X M).2.1
    have h₂ := Pseudofunctor.CoGrothendieck.map_comp_eq (cartesianBundleSectionStack Y N).2.1 p
    exact ((congrArg (fun F => F.obj z) h₁).symm.trans
      (congrArg (fun q => (Pseudofunctor.CoGrothendieck.map q).obj z) h)).trans
      (congrArg (fun F => F.obj z) h₂)
  refine ⟨hz, ?_⟩
  have key : ∀ {a b : X.toSchPseudofunctor.CoGrothendieck} (e : a = b)
      (x : (M.obj ⋙ CategoryTheory.forget AddCommGrpCat).obj (op b)),
      HEq ((M.obj ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom e).op x) x := by
    intro a b e x
    subst e
    rw [eqToHom_refl, op_id, CategoryTheory.Functor.map_id]
    rfl
  refine eq_of_heq (HEq.trans ?_ (key hz _).symm)
  subst hL
  exact totalStackPresheafBaseChangeMap_obj_section p _ _ α.hom z

end HodgeAtoms.Stack
