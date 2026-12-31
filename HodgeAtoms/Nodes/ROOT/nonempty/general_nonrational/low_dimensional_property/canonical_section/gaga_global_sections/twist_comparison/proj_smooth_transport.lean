module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
public import Hironaka.Algebra.Proj.BaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Basic.Complex.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The structure morphism of polynomial Proj over complex numbers is smooth of relative dimension N. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.twist_comparison.proj_smooth_transport"]
theorem proj_smooth_transport (N : ℕ) :
    SmoothOfRelativeDimension N (Proj.projToSpec (Fin (N + 1)) ℂ) := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ
  let R := ULift.{0, 0} ℤ
  let ι : R →+* ℂ := RingHom.comp (Int.castRingHom ℂ) ULift.ringEquiv.toRingHom
  let hR : IsTerminal (Spec (.of R)) := specULiftZIsTerminal
  let t : Spec (.of R) ≅ ⊤_ Scheme := hR.uniqueUpToIso terminalIsTerminal
  let h := @Proj.isPullback_projMap (Fin (N + 1)) R _ ℂ _ ι.toAlgebra
  let h' := h.of_iso
    (P' := Proj 𝒜) (X' := Spec (.of ℂ))
    (Y' := Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R))
    (Z' := ⊤_ Scheme)
    (fst' := Proj.projToSpec (Fin (N + 1)) ℂ)
    (snd' := @Proj.projMap (Fin (N + 1)) R _ ℂ _ ι.toAlgebra)
    (f' := terminal.from (Spec (.of ℂ)))
    (g' := terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)))
    (Iso.refl _) (Iso.refl _) (Iso.refl _) t
    (by simp) (by simp) (by exact Subsingleton.elim _ _) (by exact Subsingleton.elim _ _)
  have he : h'.isoPullback.hom ≫ ProjectiveSpace.toBase (Fin (N + 1)) (Spec (.of ℂ)) =
      Proj.projToSpec (Fin (N + 1)) ℂ := by
    change h'.isoPullback.hom ≫ pullback.fst _ _ = _
    rw [h'.isoPullback_hom_fst]
  change SmoothOfRelativeDimension N (Proj.projToSpec (Fin (N + 1)) ℂ)
  rw [← he]
  have h0 := @smoothOfRelativeDimension_comp 0 N _ _ h'.isoPullback.hom _
    (ProjectiveSpace.toBase (Fin (N + 1)) (Spec (.of ℂ))) inferInstance
    (HodgeAtoms.projective_space_smooth_relative_dimension N)
  simpa using h0
