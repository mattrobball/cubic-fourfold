module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_chow_sum
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.along_operators
import HodgeAtoms.Nodes.«def».qrr_flow.grr.along_operators.lof.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.forgetting_piece_square_cell
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack Stack.IntegralSubstack
set_option backward.isDefEq.respectTransparency false
local notation "B₀" => Spec (CommRingCat.of ℂ)

local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)

/-- A finite partition by proper flat maps of relative dimension zero on all integral scheme tests decomposes every total rational Chow class into the sum of the pushforwards of its restrictions. -/
theorem qrrClopenTotal {I : Type*} [Fintype I] {Y : StackOver B₀} (hY : IsSeparatedDMFiniteType Y)
    (X : I → StackOver B₀) (hX : ∀ i, IsSeparatedDMFiniteType (X i))
    (p : ∀ i, StackOver.Hom (X i) Y) (hp : ∀ i, IsProperMorphismDMStacks (hX i) hY (p i))
    (hf : ∀ i, IsFlatMorphismDMStacks (p i).left)
    (hd : ∀ i, IsPureRelativeDimensionDMStacks (p i).left 0)
    (partition : ∀ Z : Over B₀, IsIntegral Z.left →
      ∀ u : StackOver.Hom (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) Y,
      ∃ i, (StackOver.twoFibreProductFst u (p i)).left.IsFiberwiseEquiv ∧
        ∀ j, j ≠ i → IsEmpty (StackPoints (StackOver.twoFibreProduct u (p j)).X))
    (z : CH[Y]) :
    z = ∑ i, qrrFlowGRRPush (hX i) hY (p i) (hp i)
      (qrrFlowGRRPull (hX i) hY (p i) (hf i) 0 (hd i) z) := by
  classical
  have base : ∀ Z : Over B₀, ∀ u : StackOver.Hom
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) Y, ∀ i,
      IsFlatMorphismDMStacks (StackOver.twoFibreProductFst u (p i)).left ∧
      IsPureRelativeDimensionDMStacks (StackOver.twoFibreProductFst u (p i)).left 0 := by
    intro Z u i
    obtain ⟨sq, a, b, c⟩ := stackTwoFibreProductCartesianCell_isTwoCartesian u.left (p i).left
    obtain ⟨sq', a', b', c', _⟩ := twoCartesianSquare_swap_exact sq
    exact isFlat_and_pure_of_isTwoCartesian_left
      (top := (StackOver.twoFibreProductSnd u (p i)).left) (bottom := u.left)
      ⟨sq', a'.trans a, b'.trans c, c'.trans b⟩ (hf i) (hd i)
  induction z using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, Finset.sum_add_distrib, ← hx, ← hy]
  | of k x =>
    change DirectSum.lof ℚ ℤ (fun m => rationalChowGroup Y.X m) k x = ∑ i,
      qrrFlowGRRPush (hX i) hY (p i) (hp i) (qrrFlowGRRPull (hX i) hY (p i) (hf i) 0 (hd i)
        (DirectSum.lof ℚ ℤ (fun m => rationalChowGroup Y.X m) k x))
    conv => lhs; rw [qrrClopenSum hY X hX p hp hf hd partition base k x, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [qrrFlowGRRPull_lof]
    exact (qrrFlowGRRPush_lof (hX i) hY (p i) (hp i) k _).symm.trans
      (congrArg (qrrFlowGRRPush (hX i) hY (p i) (hp i))
        (directSum_of_rationalChowReindex (Int.add_zero k)
          (rationalChowFlatPullback (hX i) hY (p i) (hf i) 0 (hd i) k x)))

end HodgeAtoms
