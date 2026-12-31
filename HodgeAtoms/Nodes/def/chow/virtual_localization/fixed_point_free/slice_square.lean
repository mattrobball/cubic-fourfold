module

public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.twoFibreProductBaseChange.api
import HodgeAtoms.Nodes.Concepts.torsor_total_space_classifying_square
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.is_two_cartesian_equiv_two_fibre_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Construct the map from a slice times the total space of a torsor to a mixed
space. Here `e` models the neutral section of the classifying stack, `c` the
classifying map, and `g` the slice mapping to the action quotient. -/
theorem exists_cartesian_map_of_slice_square {k : Type u} [Field k]
    {V B E L Q C Z : StackOver (Spec (CommRingCat.of k))}
    (b : StackOver.Hom V B) (d : StackOver.Hom V E)
    (s : StackOver.Hom B L) (t : StackOver.Hom E L)
    (p : StackOver.Hom E C) (c : StackOver.Hom C Z) (e : StackOver.Hom L Z)
    (g : StackOver.Hom B Q) (q : StackOver.Hom Q Z)
    (θ : @Iso (B.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (g.left.vcomp q.left) (s.left.vcomp e.left))
    (hE : IsTwoCartesian t.left p.left e.left c.left)
    (hV : IsTwoCartesian b.left d.left s.left t.left) :
    ∃ m : StackOver.Hom V (StackOver.twoFibreProduct q c),
      IsTwoCartesian m.left b.left (StackOver.twoFibreProductFst q c).left g.left := by
  let compose {X Y W : StackOver (Spec (CommRingCat.of k))}
      (a : StackOver.Hom X Y) (f : StackOver.Hom Y W) : StackOver.Hom X W :=
    CategoryStruct.comp (X := X.toOver) (Y := Y.toOver) (Z := W.toOver) a f
  let r := compose s e
  let u := compose d p
  have hv : IsTwoCartesian u.left b.left c.left r.left :=
    isTwoCartesian_paste_left (isTwoCartesian_swap hE) (isTwoCartesian_swap hV) rfl rfl
  obtain ⟨i, hi, _, ⟨hb⟩⟩ := isTwoCartesian_equiv_twoFibreProduct c r u b
    (isTwoCartesian_swap hv)
  let a := StackOver.twoFibreProductBaseChange r q c g θ
  have ha := (StackOver.twoFibreProductBaseChange_isTwoCartesian r q c g θ).1
  refine ⟨compose i a, isTwoCartesian_swap ?_⟩
  exact isTwoCartesian_of_iso_top_bot hb (Iso.refl _)
    (isTwoCartesian_swap (isTwoCartesian_vcomp_fiberwiseEquiv hi ha))

end HodgeAtoms.Stack
