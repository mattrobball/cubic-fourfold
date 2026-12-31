module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

variable {X Y : Scheme} (A : CommMon (GradedObject ℕ Y.Modules)) [∀ d, (A.X d).IsQuasicoherent]
  (i : X ⟶ A.relativeProj) (p : X ⟶ Y) (hi : i ≫ A.relativeProjToBase = p)

/-- The restriction of a homogeneous section is the pullback of its section of `𝒪(d)`. -/
theorem restrictedProjCoordinateSection_def (W : Y.Opens) (d : ℕ) (s : Γ(A.X d, W)) :
    restrictedProjCoordinateSection A i p hi W d s =
      i.pullbackSectionsLE (A.relativeProjTwistingSheaf (d : ℤ))
        (A.relativeProjToBase ⁻¹ᵁ W) (p ⁻¹ᵁ W)
        (by rw [← Scheme.Hom.comp_preimage, hi])
        ((A.relativeProjToTwistingSheaf (j := d) (n := (d : ℤ)) rfl).app W s) := by
  rfl

/-- The restriction of the zero section is zero. -/
theorem restrictedProjCoordinateSection_zero (W : Y.Opens) (d : ℕ) :
    restrictedProjCoordinateSection A i p hi W d 0 = 0 := by
  rw [restrictedProjCoordinateSection_def]
  erw [map_zero, map_zero]

/-- Restriction of homogeneous sections is additive. -/
theorem restrictedProjCoordinateSection_add (W : Y.Opens) (d : ℕ) (s t : Γ(A.X d, W)) :
    restrictedProjCoordinateSection A i p hi W d (s + t) =
      restrictedProjCoordinateSection A i p hi W d s +
        restrictedProjCoordinateSection A i p hi W d t := by
  simp only [restrictedProjCoordinateSection_def]
  erw [map_add, map_add]

end HodgeAtoms
