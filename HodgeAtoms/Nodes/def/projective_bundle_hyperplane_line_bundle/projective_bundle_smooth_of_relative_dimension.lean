module

import HodgeAtoms.Nodes.«def».projective_bundle_hyperplane_line_bundle.projective_bundle_free_smooth
import HodgeAtoms.Nodes.«def».projective_bundle_hyperplane_line_bundle.projective_bundle_smooth_local_target
public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms

/-- For every scheme `Z`, positive natural number `r ≥ 1`, and quasi-coherent `𝒪_Z`-module `F`
locally free of constant rank `r`, the projective bundle projection `F.projectiveBundleπ` is smooth
of relative dimension `r - 1`. -/
@[blueprint "projective_bundle_smooth_of_relative_dimension"]
theorem projectiveBundle_smoothOfRelativeDimension
    {Z : Scheme.{u}} (F : Z.Modules) [F.IsQuasicoherent]
    (r : ℕ) (hr : 1 ≤ r)
    (hrank : ∀ z : Z, ∃ U : Z.Opens, z ∈ U ∧
      Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj F ≅ SheafOfModules.free (ULift.{u} (Fin r)))) :
    SmoothOfRelativeDimension (r - 1) F.projectiveBundleπ := by
  have hloc : ∀ z : Z, ∃ U : Z.Opens, z ∈ U ∧
      SmoothOfRelativeDimension (r - 1)
        ((Scheme.Modules.restrictFunctor U.ι).obj F).projectiveBundleπ := by
    intro z
    obtain ⟨U, hz, htriv⟩ := hrank z
    refine ⟨U, hz, ?_⟩
    exact projectiveBundle_free_smooth _ r hr htriv
  exact projectiveBundle_smooth_local_target F (r - 1) hloc

end HodgeAtoms
