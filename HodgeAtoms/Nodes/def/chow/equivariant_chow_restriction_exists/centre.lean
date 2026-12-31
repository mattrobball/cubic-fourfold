module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.twoFibreProductBaseChange.api
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_refined_gysin_public.equivariantChowRefinedGysin.api
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.Concepts.torsor_total_space_classifying_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.is_two_cartesian_equiv_two_fibre_product

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A Cartesian change of the immersion and a compatible change of the test
give a Cartesian change of the centre over the test. -/
theorem exists_cartesian_change_of_centre {K : Type u} [Field K]
    {Y' Y Z Y₁' Y₁ Z₁ : StackOver (Spec (CommRingCat.of K))}
    (i : StackOver.Hom Y' Y) (i₁ : StackOver.Hom Y₁' Y₁)
    (g : StackOver.Hom Z Y) (g₁ : StackOver.Hom Z₁ Y₁)
    (p : StackOver.Hom Z₁ Z) (v : StackOver.Hom Y₁ Y) (v' : StackOver.Hom Y₁' Y')
    (hbase : IsTwoCartesian v'.left i₁.left i.left v.left)
    (hg : Nonempty (@Iso (Z₁.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (g₁.left.vcomp v.left) (p.left.vcomp g.left))) :
    ∃ q : StackOver.Hom (StackOver.twoFibreProduct g₁ i₁) (StackOver.twoFibreProduct g i),
      IsTwoCartesian q.left (StackOver.twoFibreProductFst g₁ i₁).left
        (StackOver.twoFibreProductFst g i).left p.left ∧
      Nonempty (@Iso ((StackOver.twoFibreProduct g₁ i₁).X.toSchPseudofunctor ⟶
        Y'.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
        ((StackOver.twoFibreProductSnd g₁ i₁).left.vcomp v'.left)
        (q.left.vcomp (StackOver.twoFibreProductSnd g i).left)) := by
  let t : StackOver.Hom Z₁ Y := (show Z₁.toOver ⟶ Y.toOver from g₁ ≫ v)
  let a := StackOver.twoFibreProductFst g₁ i₁
  let b : StackOver.Hom (StackOver.twoFibreProduct g₁ i₁) Y' :=
    (show (StackOver.twoFibreProduct g₁ i₁).toOver ⟶ Y'.toOver from
      StackOver.twoFibreProductSnd g₁ i₁ ≫ v')
  have hc : IsTwoCartesian b.left a.left i.left t.left :=
    isTwoCartesian_paste_left hbase
      (isTwoCartesian_swap (stackTwoFibreProductCartesianCell g₁.left i₁.left).1) rfl rfl
  obtain ⟨e, he, ⟨es⟩, ⟨ef⟩⟩ :=
    isTwoCartesian_equiv_twoFibreProduct i t b a (isTwoCartesian_swap hc)
  obtain ⟨θ⟩ := hg
  let m := StackOver.twoFibreProductBaseChange t g i p θ.symm
  obtain ⟨hm, l, hl⟩ := StackOver.twoFibreProductBaseChange_isTwoCartesian t g i p θ.symm
  obtain ⟨ls⟩ := nonempty_iso_of_modification_isIso l hl
  refine ⟨(show (StackOver.twoFibreProduct g₁ i₁).toOver ⟶
    (StackOver.twoFibreProduct g i).toOver from e ≫ m), ?_, ?_⟩
  · exact isTwoCartesian_swap (isTwoCartesian_of_iso_top_bot ef (Iso.refl _)
      (isTwoCartesian_swap (isTwoCartesian_vcomp_fiberwiseEquiv he hm)))
  · exact ⟨es.symm ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) e.left ls.symm ≪≫
      (Pseudofunctor.StrongTrans.associator _ _ _).symm⟩

end HodgeAtoms.Stack
