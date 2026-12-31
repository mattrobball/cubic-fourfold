module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_public.TorusFixedDiagram
import Mathlib.Data.Fintype.Order
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_exists.stage
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_exists.refinement
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_exists.cocone

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

variable {S : Scheme.{u}} {T : Grp (Over S)}

/-- Coherent fixing descends, and change of groups commutes with restriction and forgetting. -/
@[blueprint "torus_fixed_diagram_exists"]
theorem torusFixedDiagram_exists (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val) :
    Nonempty (TorusFixedDiagram X A) := by
  obtain ⟨Y, hfe, hr, hri, hrc⟩ := torusFixedStage_exists X A
  obtain ⟨D, hfe', hr', hri', hrc', hf, hfn, hfi, hfc⟩ :=
    torusFixedRefinementDiagram_exists X A Y hfe hr hri hrc
  obtain ⟨c, hcc, hev, hevn⟩ :=
    torusFixedForgetCocone_exists X A D hfe' hr' hri' hrc' hf hfn hfi hfc
  exact ⟨⟨D, hfe', hr', hri', hrc', hf, hfn, hfi, hfc, c, hcc, hev, hevn⟩⟩

end HodgeAtoms
