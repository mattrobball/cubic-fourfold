module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_proper.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.dm_two_fibre_product_fst_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.two_fibre_product_dm_finite_type

public section
open AlgebraicGeometry CategoryTheory HodgeAtoms.Stack
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
local notation "Hom" => StackOver.Hom

/-- The ordered arm product and its product with the centre are proper.
The two projections exhibit the latter as a product over the base. -/
theorem bigJFixed_arm_product_proper {m : ℕ} (B : Fin (m+1) → StackOver S)
    (hB : ∀ i, IsSeparatedDMFiniteType (B i))
    (prB : ∀ i, dmFiniteTypeProperStacks.IsProperStack (B i))
    {C : StackOver S} (hC : IsSeparatedDMFiniteType C)
    (prC : dmFiniteTypeProperStacks.IsProperStack C) :
    let R := bigJFixedOrderedMatching (C := B (Fin.last m)) (F := baseStackL S)
      (fun j : Fin m => B j.castSucc) (fun _ => toBaseHomL (B (Fin.last m)))
      (fun j => toBaseHomL (B j.castSucc))
    let P := StackOver.twoFibreProduct (toBaseHomL R.1) (toBaseHomL C)
    let x := StackOver.twoFibreProductFst (toBaseHomL R.1) (toBaseHomL C)
    let y := StackOver.twoFibreProductSnd (toBaseHomL R.1) (toBaseHomL C)
    IsSeparatedDMFiniteType R.1 ∧ dmFiniteTypeProperStacks.IsProperStack R.1 ∧
    IsSeparatedDMFiniteType P ∧ dmFiniteTypeProperStacks.IsProperStack P ∧
    IsTwoCartesian x.left y.left R.1.toBase C.toBase := by
  intro R P x y
  have hS := baseStackL_dm ℂ
  obtain ⟨hR,prR⟩ := bigJFixed_tower_proper (hB (Fin.last m)) hS (prB (Fin.last m))
    (fun j : Fin m => B j.castSucc) (fun _ => toBaseHomL (B (Fin.last m)))
    (fun j => toBaseHomL (B j.castSucc)) (fun j => hB j.castSucc) (fun j => prB j.castSucc)
  have hP : IsSeparatedDMFiniteType P := twoFibreProduct_dmFiniteType hC hS hR _ _
  have hx : IsProperMorphismDMStacks hP hR x :=
    dmStacks_twoFibreProductFst_isProper hR hS hC _ _ hP (properDMStack_hom_isProper hC hS prC _)
  have pc : IsProperMorphismDMStacks hP hS (cmp x (toBaseHomL R.1)) :=
    dmStackProperComposition hP hR hS _ _ hx (properDMStack_hom_isProper hR hS prR _)
  refine ⟨hR,prR,hP,isProperStack_of_isProperMorphismDMStacks_toBase hP hS pc ?_,?_⟩
  · rw [Over.comp_left,toBaseHomL_left]
    exact Over.w x
  · have h := twoFibreProduct_cartesian (toBaseHomL R.1) (toBaseHomL C)
    rw [toBaseHomL_left,toBaseHomL_left] at h
    exact h

end HodgeAtoms
