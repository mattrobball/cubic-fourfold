module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_sheaf_public.simplicialSpaceEtaleSite_degreeInclusion
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

namespace SimplicialSpaceEtaleSite

variable (D : SemiSimplexCategoryᵒᵖ ⥤ Spaces.AlgSpace.{u})

/-- The inclusion of the small étale site of the degree-`n` algebraic space `D_n` into the total
étale site of `D`: the canonical degree inclusion `simplicialSpaceEtaleSite_degreeInclusion`
specialized to `SemiSimplexCategory`. -/
def degreeInclusion (n : SemiSimplexCategoryᵒᵖ) :
    AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor ⥤
      SimplicialSpaceEtaleSite D :=
  simplicialSpaceEtaleSite_degreeInclusion D n




end SimplicialSpaceEtaleSite








end HodgeAtoms.Stack
