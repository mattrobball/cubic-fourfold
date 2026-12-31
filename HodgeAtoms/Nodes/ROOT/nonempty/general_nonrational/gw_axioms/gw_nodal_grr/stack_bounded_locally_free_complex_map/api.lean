module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.stack_bounded_locally_free_complex_map
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.stack_bounded_locally_free_complex_map

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

namespace StackBoundedLocallyFreeComplexMap

variable {X : StackInGroupoids.{u}} {K L : StackBoundedLocallyFreeComplex X}

/-- The degree-`i` component of the induced small étale morphism is the inverse term
identification, the étale map of the conjugated component, and the forward identification. -/
theorem etaleMap_f (f : StackBoundedLocallyFreeComplexMap K L) (i : ℤ) :
    (etaleMap f).f i =
      (K.etaleIso i).inv ≫
        stackFiniteLocallyFree_toEtaleMap
          ((K.termIso i).hom ≫ f.complexMap.f i ≫ (L.termIso i).inv) ≫
        (L.etaleIso i).hom := by
  rfl

end StackBoundedLocallyFreeComplexMap

end HodgeAtoms.Stack
