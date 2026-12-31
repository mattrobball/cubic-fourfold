module

public import HodgeAtoms.Nodes.«def».qrr_flow.grr.residue_singular
import StacksFrontier.AlgebraicGeometry.Curves.NodalFamilyCriterion
import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.Properties
import StacksFrontier.AlgebraicGeometry.Chow.TensorZeroScheme.DecompositionBaseChange

public section
open CategoryTheory AlgebraicGeometry
open Stacks.AlgebraicGeometry.SheafOfModules (IsFiniteLocallyFreeOfRank)
open Stacks.AlgebraicGeometry.Scheme.IdealSheafData (subschemeLift subschemeLift_subschemeι)

namespace HodgeAtoms

/-- A closed subscheme of a nodal curve on which the relative differentials admit
a rank two locally free quotient is formally unramified over the base. -/
theorem qrrCoverNode_unramified {X V Z : Scheme.{0}} (p : X ⟶ V)
    (hp : Stacks.AlgebraicGeometry.IsAtWorstNodalOfRelativeDimensionOne p)
    (inc : Z ⟶ X) [IsClosedImmersion inc]
    (E : Z.Modules) (hE : IsFiniteLocallyFreeOfRank.{0,0,0} E 2)
    (d : (Scheme.Modules.pullback inc).obj (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials p)
      ⟶ E) (hd : Epi d) : FormallyUnramified (inc ≫ p) := by
  have : LocallyOfFinitePresentation p :=
    ((Stacks.AlgebraicGeometry.syntomicOfRelativeDimension_iff_flat_locallyOfFinitePresentation_lci_fibres
      p 1).mp hp.1).2.1
  have h := qrrCoverResidue_singular p inc E hE d
  let i := (Stacks.AlgebraicGeometry.relativeSingularIdeal p).subschemeι
  let j := subschemeLift inc h
  have hj : j ≫ i = inc := subschemeLift_subschemeι inc h
  have : IsClosedImmersion (j ≫ i) := hj.symm ▸ ‹IsClosedImmersion inc›
  have := IsClosedImmersion.of_comp j i
  have : Stacks.AlgebraicGeometry.Unramified (i ≫ p) := hp.2
  have := Stacks.AlgebraicGeometry.formallyUnramified_of_unramified (i ≫ p)
  rw [← hj, Category.assoc]
  exact MorphismProperty.comp_mem (@FormallyUnramified) j (i ≫ p) (by infer_instance) ‹_›

end HodgeAtoms
