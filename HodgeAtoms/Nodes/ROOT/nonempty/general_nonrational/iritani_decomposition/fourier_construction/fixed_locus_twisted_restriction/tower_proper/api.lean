module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_product
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_product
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

/-- The ordered matching tower remains proper at every stage, even if
the node target is only separated and of finite type. -/
theorem bigJFixed_tower_proper {C F : StackOver S}
    (hC : IsSeparatedDMFiniteType C) (hF : IsSeparatedDMFiniteType F)
    (prC : dmFiniteTypeProperStacks.IsProperStack C)
    {n : ℕ} (B : Fin n → StackOver S)
    (a : Fin n → Hom C F) (b : ∀ i, Hom (B i) F)
    (hB : ∀ i, IsSeparatedDMFiniteType (B i))
    (prB : ∀ i, dmFiniteTypeProperStacks.IsProperStack (B i)) :
    let D := bigJFixedOrderedMatching B a b
    IsSeparatedDMFiniteType D.1 ∧ dmFiniteTypeProperStacks.IsProperStack D.1 := by
  induction n with
  | zero => exact ⟨hC,prC⟩
  | succ n ih =>
    let D := bigJFixedOrderedMatching (fun j : Fin n => B j.succ)
      (fun j => a j.succ) (fun j => b j.succ)
    obtain ⟨hD,prD⟩ := ih (fun j => B j.succ) (fun j => a j.succ)
      (fun j => b j.succ) (fun j => hB j.succ) (fun j => prB j.succ)
    let f : Hom D.1 F := cmp D.2.1 (a 0)
    let X := StackOver.twoFibreProduct f (b 0)
    let p := StackOver.twoFibreProductFst f (b 0)
    have hX : IsSeparatedDMFiniteType X := twoFibreProduct_dmFiniteType (hB 0) hF hD (b 0) f
    have hp : IsProperMorphismDMStacks hX hD p :=
      dmStacks_twoFibreProductFst_isProper hD hF (hB 0) _ _ hX
        (properDMStack_hom_isProper (hB 0) hF (prB 0) _)
    have hS := baseStackL_dm ℂ
    have pc : IsProperMorphismDMStacks hX hS (cmp p (toBaseHomL D.1)) :=
      dmStackProperComposition hX hD hS _ _ hp (properDMStack_hom_isProper hD hS prD _)
    exact ⟨hX,isProperStack_of_isProperMorphismDMStacks_toBase hX hS pc (by
      rw [Over.comp_left,toBaseHomL_left]
      exact Over.w p)⟩

end HodgeAtoms
