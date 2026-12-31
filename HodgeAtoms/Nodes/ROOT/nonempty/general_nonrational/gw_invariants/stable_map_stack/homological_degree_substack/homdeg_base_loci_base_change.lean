module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_object_property
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.homdeg_base_loci_base_change_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.homdeg_base_loci_base_change_factor
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import Mathlib.AlgebraicGeometry.Restrict

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

@[blueprint "homdeg_base_loci_base_change"]
theorem homdeg_base_loci_base_change
    (Y : AlgebraicGeometry.SmoothProjectiveComplexVariety) (n : ℕ) :
    let F := markedMapSlicePseudofunctor Y.structureMap n
    let degree := markedMapDegreeObjectProperty Y.structureMap n
    ∀ (S : Over (Spec (.of ℂ))) (ξ : F.obj (LocallyDiscrete.mk (op S))),
      let U := markedMapDescendedDegreeOpen Y.structureMap n S ξ
      ∀ (S' : Over (Spec (.of ℂ))) (g : S' ⟶ S),
        let ξ' := (F.map g.op.toLoc).toFunctor.obj ξ
        let U' := markedMapDescendedDegreeOpen Y.structureMap n S' ξ'
        (∀ γ, U' γ = g.left ⁻¹ᵁ U γ ∧
          Nonempty (Over.mk (U' γ).ι ≅ Over.mk (pullback.fst g.left (U γ).ι))) ∧
        ∀ β, (degree β).prop (LocallyDiscrete.mk (op S')) ξ' ↔
          let Sβ := Over.mk ((U β).ι ≫ S.hom)
          let j : Sβ ⟶ S := Over.homMk (U β).ι rfl
          ∃! lift : S' ⟶ Sβ, lift ≫ j = g := by
  dsimp only
  intro S ξ S' g
  have hOpen : ∀ γ, markedMapDescendedDegreeOpen Y.structureMap n S'
        (((markedMapSlicePseudofunctor Y.structureMap n).map g.op.toLoc).toFunctor.obj ξ) γ
      = g.left ⁻¹ᵁ markedMapDescendedDegreeOpen Y.structureMap n S ξ γ :=
    homdeg_base_loci_base_change_open Y n S ξ S' g
  constructor
  · intro γ
    have hUeq := hOpen γ
    refine ⟨hUeq, ?_⟩
    rw [hUeq]
    exact ⟨Over.isoMk (pullbackRestrictIsoRestrict g.left _).symm
      (pullbackRestrictIsoRestrict_inv_fst g.left _)⟩
  · exact homdeg_base_loci_base_change_factor Y n S ξ S' g hOpen

end HodgeAtoms.Stack
