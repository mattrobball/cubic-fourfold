module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms.Stack

universe u

/-- Read the defining ideal of an affine scheme map in the original coordinate ring. -/
theorem expansionIdeal_specMap {R S : CommRingCat.{u}} (φ : R ⟶ S) :
    ((Spec.map φ).ker.sections ⊤).comap (Scheme.ΓSpecIso R).inv.hom = RingHom.ker φ.hom := by
  have h := (Spec.map φ).ker.sections_eq_ideal ⟨⊤, isAffineOpen_top _⟩
  rw [Scheme.Hom.ker_Spec_map_ideal_top] at h
  exact (congrArg (Ideal.comap (Scheme.ΓSpecIso R).inv.hom) h).trans
    (Ideal.comap_map_of_bijective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv))

end HodgeAtoms.Stack
