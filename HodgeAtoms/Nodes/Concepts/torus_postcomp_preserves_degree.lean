module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.act
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.ofModObj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.descended_degree_open
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.Concepts.torus_model_postcomp_transfer

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj

namespace HodgeAtoms

/-- Postcomposition by a `U`-point of a split torus acting algebraically on a smooth projective
complex variety preserves the condition that the descended degree-`β` open locus is the whole
base `U`. -/
@[blueprint "torus_postcomp_preserves_degree"]
theorem torus_postcomp_preserves_degree
    (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (U : Over (Spec (.of ℂ))) (g : U ⟶ T.X)
    (ξ : MarkedMapObject Y.structureMap U.hom n)
    (hξ : markedMapDescendedDegreeOpen Y.structureMap n U ξ β = ⊤) :
    markedMapDescendedDegreeOpen Y.structureMap n U
      ((markedMapPostcompAct (TargetPresheafAction.ofModObj T Y.over) n U g).obj ξ) β = ⊤ := by
  rw [eq_top_iff, ← hξ]
  refine iSup₂_le fun W hW => iSup_le fun m => ?_
  obtain ⟨m', hm'⟩ := torusModelPostcompTransfer Y T hT n β U g ξ W hW m
  refine le_trans ?_ (le_iSup₂_of_le W hW (le_iSup_of_le m' le_rfl))
  exact le_of_eq hm'

end HodgeAtoms
