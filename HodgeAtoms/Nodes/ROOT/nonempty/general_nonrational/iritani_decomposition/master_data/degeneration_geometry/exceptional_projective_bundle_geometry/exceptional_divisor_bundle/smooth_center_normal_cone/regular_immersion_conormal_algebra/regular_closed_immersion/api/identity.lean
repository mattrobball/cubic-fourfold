module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra.regular_closed_immersion
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra.regular_closed_immersion
import Mathlib.AlgebraicGeometry.AffineScheme

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- The identity morphism of every scheme is a regular closed immersion. -/
theorem isRegularClosedImmersion_id (X : Scheme.{u}) :
    IsRegularClosedImmersion (𝟙 X) := by
  refine ⟨inferInstance, ?_⟩
  intro x
  obtain ⟨U, hU, hxU, _⟩ :=
    exists_isAffineOpen_mem_and_subset (U := ⊤)
      (show x ∈ (⊤ : X.Opens) from by simp)
  refine ⟨⟨U, hU⟩, ?_, ⟨[], ?_, ?_⟩⟩
  · simpa using hxU
  · letI : Nonempty (↑U) := ⟨⟨x, hxU⟩⟩
    haveI : Nontrivial Γ(X, U) := Scheme.component_nontrivial X U
    refine ⟨⟨?_⟩, ?_⟩
    · intro i hi
      simp at hi
    · simpa using (top_ne_bot : (⊤ : Submodule Γ(X, U) Γ(X, U)) ≠ ⊥)
  · simp

end HodgeAtoms
