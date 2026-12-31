module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.twoFibreProductBaseChange
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.twoFibreProductBaseChange.api
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Base change of the two-fibre product `Z ×_Y Y'` along a flat map `p : Z₁ ⟶ Z` of pure
relative dimension `n`: there is a morphism `q : Z₁ ×_Y Y' ⟶ Z ×_Y Y'` whose square over the
first projections and `p` is 2-Cartesian, and `q` is flat of pure relative dimension `n`. -/
theorem exists_twoFibreProductBaseChange_flat_pure {K : Type u} [Field K]
    {Y' Y Z Z₁ : StackOver (Spec (CommRingCat.of K))}
    (i : StackOver.Hom Y' Y) (g : StackOver.Hom Z Y) (p : StackOver.Hom Z₁ Z)
    (hp : IsFlatMorphismDMStacks p.left) (n : ℕ)
    (hn : IsPureRelativeDimensionDMStacks p.left n) :
    ∃ q : StackOver.Hom
        (StackOver.twoFibreProduct (show Z₁.toOver ⟶ Y.toOver from p ≫ g) i)
        (StackOver.twoFibreProduct g i),
      IsFlatMorphismDMStacks q.left ∧ IsPureRelativeDimensionDMStacks q.left n ∧
      IsTwoCartesian q.left
        (StackOver.twoFibreProductFst
          (show Z₁.toOver ⟶ Y.toOver from p ≫ g) i).left
        (StackOver.twoFibreProductFst g i).left p.left := by
  let g₁ : StackOver.Hom Z₁ Y := (show Z₁.toOver ⟶ Y.toOver from p ≫ g)
  let θ : @Iso (Z₁.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((p.left : Z₁.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor) ≫
        (g.left : Z.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor))
      (g₁.left : Z₁.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) :=
    eqToIso rfl
  let q := StackOver.twoFibreProductBaseChange g₁ g i p θ
  have hcart : IsTwoCartesian q.left
      (StackOver.twoFibreProductFst g₁ i).left
      (StackOver.twoFibreProductFst g i).left p.left :=
    (StackOver.twoFibreProductBaseChange_isTwoCartesian g₁ g i p θ).1
  obtain ⟨hqflat, hqn⟩ :=
    isFlat_and_pure_of_isTwoCartesian_left (isTwoCartesian_swap hcart) hp hn
  exact ⟨q, hqflat, hqn, hcart⟩

end HodgeAtoms.Stack
