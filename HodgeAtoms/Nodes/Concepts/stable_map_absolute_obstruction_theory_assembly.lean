module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory_homology

public noncomputable section

open CategoryTheory
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

/-- The homotopy-fiber data and the two homology claims of the absolute obstruction theory
assemble into a `StableMapAbsoluteObstructionTheory`. -/
theorem nonempty_stableMapAbsoluteObstructionTheory
    {X B S : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X B) (h : StackInGroupoids.Hom B S)
    (f : StackInGroupoids.Hom X S) (hf : f = g.vcomp h)
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack S)
    (rel : RelativePerfectObstructionTheory g hX hB)
    (pF : RelativeDmCotangentPresentation f)
    (trans : StackCotangentTransitivityForComposite g h hX hB hS
      rel.presentation (hf ▸ pF)) :
    Nonempty (StableMapAbsoluteObstructionTheory g h f hf hX hB hS rel pF trans) := by
  obtain ⟨hfbr, morphism, hcomm_changeBase, hcomm_out⟩ :=
    stableMapAbsoluteObstructionTheory_fiberData g h f hf hX hB hS rel pF trans
  have hIso := stableMapAbsoluteObstructionTheory_isoH0 g h f hf hX hB hS rel pF trans
    hfbr morphism hcomm_changeBase hcomm_out
  have hEpi := stableMapAbsoluteObstructionTheory_epiHMinus1 g h f hf hX hB hS rel pF trans
    hfbr morphism hcomm_changeBase hcomm_out
  exact ⟨{
    homotopyFiber := hfbr
    morphism := morphism
    comm_changeBase := hcomm_changeBase
    comm_out := hcomm_out
    isoH0 := hIso
    epiHMinus1 := hEpi }⟩

end HodgeAtoms.Stack
