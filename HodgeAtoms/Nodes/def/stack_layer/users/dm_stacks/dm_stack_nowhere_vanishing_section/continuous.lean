module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Any lift of the open-subscheme functor to the small étale site is continuous. -/
@[blueprint "def.stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.continuous"]
theorem openRestriction_isContinuous (Y : SchPseudofunctor.{u}) (U : Scheme.{u})
    (G : U.Opens ⥤ AlgebraicSpaceEtaleObject Y)
    (e : G ⋙ ({ obj := fun V => V.V
                map := fun f => EtaleSiteHom.φ f
                map_id := fun V => rfl
                map_comp := fun f g => rfl } :
        AlgebraicSpaceEtaleObject Y ⥤ AlgSpace.{u}) ≅
      U.restrictFunctor ⋙ Over.forget U ⋙ AlgSpace.ofScheme) :
    G.IsContinuous (Opens.grothendieckTopology U) (etaleTopology Y) := by
  have hpres : ∀ {X : U.Opens} (E : (Opens.grothendieckTopology U).OneHypercover X),
      E.IsPreservedBy G (etaleTopology Y) := by
    intro X E
    refine ⟨?_, ?_⟩
    · exact Precoverage.generate_mem_toGrothendieck (openRestriction_cover_zero Y U G e E)
    · intro i₁ i₂ W p₁ p₂ h
      exact openRestriction_cover_one Y U G e E i₁ i₂ p₁ p₂ h
  haveI : G.PreservesOneHypercovers (Opens.grothendieckTopology U) (etaleTopology Y) := hpres
  exact Functor.isContinuous_of_preservesOneHypercovers G _ _


end HodgeAtoms.Stack
