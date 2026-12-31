module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.representable_open_immersion_two_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Representable open immersions of stacks over a scheme are stable under base change along any
morphism of stacks: the second projection of the 2-fibre product is representable open. -/
@[blueprint "forgetting_piece_open_immersion"]
theorem representableOpenImmersion_twoFibreProductSnd {B : Scheme.{u}}
    {X Y Z : StackOver B}
    (j : StackOver.Hom X Y)
    (hj : representableOpenImmersion Y.X.toSchPseudofunctor X.X.toSchPseudofunctor j.left)
    (g : StackOver.Hom Z Y) :
    representableOpenImmersion Z.X.toSchPseudofunctor
      (StackOver.twoFibreProduct j g).X.toSchPseudofunctor
      (StackOver.twoFibreProductSnd j g).left := by
  have hprod : IsTwoCartesian (StackOver.twoFibreProductFst j g).left
      (StackOver.twoFibreProductSnd j g).left j.left g.left :=
    stackTwoFibreProductCartesianCell_isTwoCartesian j.left g.left
  exact representableOpenImmersion_of_twoCartesian (isTwoCartesian_swap hprod) hj

/-- Over a piece `j : P → M` of a partition, the square obtained by pulling back a 2-Cartesian
square `(p, π)` with apex `M'` along `j` and the forgetful morphism `g : M' → M` is 2-Cartesian:
it has apex the 2-fibre product `P ×_M M'`, first projection the forgetful map `P ×_M M' → P`,
second projection the composite `P ×_M M' → M' → C`, and commutativity cell induced by the
commutation modification of the 2-fibre product and the original cell. -/
@[blueprint "forgetting_piece_square"]
theorem forgettingPieceSquare {K : Type u} [Field K]
    {M M' P : StackOver (Spec (CommRingCat.of K))}
    {B C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom M.X B) (π : StackInGroupoids.Hom C B)
    (g : StackOver.Hom M' M) (d : StackInGroupoids.Hom M'.X C)
    (square : TwoCartesianSquare p π)
    (hapex : square.apex = M'.X.toSchPseudofunctor)
    (hfst : HEq square.fst g.left) (hsnd : HEq square.snd d)
    (j : StackOver.Hom P M) :
    ∃ (a : (((StackOver.twoFibreProductFst j g).left ≫ (j.left ≫ p) :
              (StackOver.twoFibreProduct j g).X.toSchPseudofunctor ⟶
                B.toSchPseudofunctor)) ≅
            (((StackOver.twoFibreProductSnd j g).left ≫ d) ≫ π :
              (StackOver.twoFibreProduct j g).X.toSchPseudofunctor ⟶
                B.toSchPseudofunctor))
      (s : TwoCartesianSquare (j.left ≫ p) π),
      s.apex = (StackOver.twoFibreProduct j g).X.toSchPseudofunctor ∧
      HEq s.fst (StackOver.twoFibreProductFst j g).left ∧
      HEq s.snd ((StackOver.twoFibreProductSnd j g).left ≫ d) ∧
      HEq s.comm a := by
  have hprod : IsTwoCartesian (StackOver.twoFibreProductFst j g).left
      (StackOver.twoFibreProductSnd j g).left j.left g.left :=
    stackTwoFibreProductCartesianCell_isTwoCartesian j.left g.left
  have hglob : IsTwoCartesian g.left d p π := ⟨square, hapex, hfst, hsnd⟩
  have hsw : IsTwoCartesian
      ((StackOver.twoFibreProductSnd j g).left ≫ d)
      (StackOver.twoFibreProductFst j g).left π (j.left ≫ p) := by
    refine isTwoCartesian_paste_left (hcart := isTwoCartesian_swap hglob)
      (hapex := isTwoCartesian_swap hprod) ?_ ?_
    · rfl
    · rfl
  have hout : IsTwoCartesian (StackOver.twoFibreProductFst j g).left
      ((StackOver.twoFibreProductSnd j g).left ≫ d) (j.left ≫ p) π :=
    isTwoCartesian_swap hsw
  obtain ⟨s, hs, hf, hsd⟩ := hout
  have hex : ∃ a : (((StackOver.twoFibreProductFst j g).left ≫ (j.left ≫ p) :
              (StackOver.twoFibreProduct j g).X.toSchPseudofunctor ⟶
                B.toSchPseudofunctor)) ≅
            (((StackOver.twoFibreProductSnd j g).left ≫ d) ≫ π :
              (StackOver.twoFibreProduct j g).X.toSchPseudofunctor ⟶
                B.toSchPseudofunctor),
      HEq s.comm a := by
    rcases s with ⟨hsrc, htgt, hbase, apex, fst, snd, comm, he⟩
    dsimp only at hs hf hsd ⊢
    subst hs
    cases eq_of_heq hf
    cases eq_of_heq hsd
    exact ⟨comm, HEq.rfl⟩
  obtain ⟨a, ha⟩ := hex
  exact ⟨a, s, hs, hf, hsd, ha⟩

end HodgeAtoms.Stack
