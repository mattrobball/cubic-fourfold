module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».projective_bundle_hyperplane_line_bundle.affine_projective_bundle_free_smooth
import HodgeAtoms.Nodes.«def».projective_bundle_hyperplane_line_bundle.projective_bundle_free_smooth_local
import HodgeAtoms.Nodes.«def».projective_bundle_hyperplane_line_bundle.projective_bundle_smooth_local_target

@[expose] public section
open AlgebraicGeometry CategoryTheory
universe u
namespace HodgeAtoms

/-- A projective bundle of a globally free module has the expected relative dimension. -/
@[blueprint "projective_bundle_free_smooth"]
theorem projectiveBundle_free_smooth {Z : Scheme.{u}} (F : Z.Modules) [F.IsQuasicoherent]
    (r : ℕ) (hr : 1 ≤ r)
    (h : Nonempty (F ≅ SheafOfModules.free (ULift.{u} (Fin r)))) :
    SmoothOfRelativeDimension (r - 1) F.projectiveBundleπ := by
  exact HodgeAtoms.projectiveBundle_smooth_local_target F (r - 1)
    (HodgeAtoms.projectiveBundle_free_smooth_local F r hr h
      (fun (R : Type u) [CommRing R] =>
        HodgeAtoms.affineProjectiveBundle_free_smooth R r hr))
end HodgeAtoms
