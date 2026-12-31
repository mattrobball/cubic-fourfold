module

public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import all TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Unfolding of `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackFreeIso` as the
underlying-module pullback-of-free isomorphism conjugated by the pullback and free-sheaf
identifications. -/
theorem pullbackFreeIso_def {T D : Scheme.{u}} (π : T ⟶ D) (I : Type u) [Finite I] :
    FiniteLocallyFreeSheaf.pullbackFreeIso π I =
      ObjectProperty.isoMk _
        ((CategoryTheory.eqToIso (by
            rw [FiniteLocallyFreeSheaf.pullback_obj_obj,
              FiniteLocallyFreeSheaf.free_obj]; rfl)) ≪≫
          SheafOfModules.pullbackObjFreeIso π.toRingCatSheafHom I ≪≫
          (CategoryTheory.eqToIso (FiniteLocallyFreeSheaf.free_obj T I).symm)) := by
  rfl

end HodgeAtoms.Stack
