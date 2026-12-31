module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_product
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_product
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.two_fibre_product_dm_finite_type

public section
open AlgebraicGeometry CategoryTheory HodgeAtoms.Stack
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
local notation "Hom" => StackOver.Hom

/-- One stage of the ordered matching over the base: it is the product over
the base of the tail matching with the head branch, and its projections are
those of the tail composed with the first projection, and the second
projection. -/
theorem bigJFixedOrderedMatching_step {C : StackOver S} {n : ℕ} (B : Fin (n+1) → StackOver S) :
    let T := bigJFixedOrderedMatching (C := C) (F := baseStackL S) (fun i : Fin n => B i.succ)
      (fun _ => toBaseHomL C) (fun i => toBaseHomL (B i.succ))
    let M := bigJFixedOrderedMatching (C := C) (F := baseStackL S) B
      (fun _ => toBaseHomL C) (fun i => toBaseHomL (B i))
    ∃ (v : Hom M.1 T.1) (w : Hom M.1 (B 0)),
      IsTwoCartesian v.left w.left T.1.toBase (B 0).toBase ∧
      M.2.1 = cmp v T.2.1 ∧ M.2.2 0 = w ∧ ∀ j : Fin n, M.2.2 j.succ = cmp v (T.2.2 j) := by
  intro T M
  have cart := twoFibreProduct_cartesian (cmp T.2.1 (toBaseHomL C)) (toBaseHomL (B 0))
  have h₁ : (cmp T.2.1 (toBaseHomL C)).left = T.1.toBase := by
    rw [Over.comp_left, toBaseHomL_left]
    exact Over.w T.2.1
  rw [h₁, toBaseHomL_left] at cart
  exact ⟨StackOver.twoFibreProductFst (cmp T.2.1 (toBaseHomL C)) (toBaseHomL (B 0)),
    StackOver.twoFibreProductSnd (cmp T.2.1 (toBaseHomL C)) (toBaseHomL (B 0)),
    cart, rfl, rfl, fun _ => rfl⟩

/-- Every stage of the ordered matching over the base is separated
Deligne–Mumford of finite type. -/
theorem bigJFixedOrderedMatching_dm {C : StackOver S} (hC : IsSeparatedDMFiniteType C)
    {n : ℕ} (B : Fin n → StackOver S) (hB : ∀ i, IsSeparatedDMFiniteType (B i)) :
    IsSeparatedDMFiniteType (bigJFixedOrderedMatching (C := C) (F := baseStackL S) B
      (fun _ => toBaseHomL C) (fun i => toBaseHomL (B i))).1 := by
  induction n with
  | zero => exact hC
  | succ n ih =>
    exact twoFibreProduct_dmFiniteType (hB 0) (baseStackL_dm ℂ)
      (ih (fun j => B j.succ) (fun j => hB j.succ)) (toBaseHomL (B 0)) _

end HodgeAtoms
