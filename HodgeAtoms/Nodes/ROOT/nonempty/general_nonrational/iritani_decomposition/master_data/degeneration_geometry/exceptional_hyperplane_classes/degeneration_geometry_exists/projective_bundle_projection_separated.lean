module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms

/-- A projective bundle of a quasi-coherent module is separated over its base,
without a finite generation assumption. -/
@[blueprint "projective_bundle_projection_separated"]
theorem projectiveBundleProjectionSeparated {X : Scheme} (F : X.Modules)
    [F.IsQuasicoherent] : IsSeparated F.projectiveBundleπ := by
  classical
  choose U hU hxU _ using fun x : X =>
    exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from Set.mem_univ _)
  refine IsZariskiLocalAtTarget.of_iSup_eq_top U
    (eq_top_iff.mpr fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hxU x⟩) fun x => ?_
  let V : X.affineOpens := ⟨U x, hU x⟩
  have h₁ : IsPullback ((projectiveBundleGluingData F).natTrans.app V)
      (colimit.ι (projectiveBundleGluingData F).functor V) (U x).ι F.projectiveBundleπ :=
    (projectiveBundleGluingData F).isPullback_natTrans_ι_toBase V
  have h₂ := isPullback_morphismRestrict F.projectiveBundleπ (U x)
  have : IsSeparated ((projectiveBundleGluingData F).natTrans.app V) := by
    change IsSeparated (affineProjectiveBundle.π Γ(X, U x) Γ(F, U x) ≫ (hU x).isoSpec.inv)
    unfold affineProjectiveBundle.π
    infer_instance
  exact (MorphismProperty.arrow_mk_iso_iff @IsSeparated
    (Arrow.isoMk (h₁.flip.isoIsPullback _ _ h₂.flip) (Iso.refl _)
      ((h₁.flip.isoIsPullback_hom_snd _ _ h₂.flip).trans (Category.comp_id _).symm))).mp this

end HodgeAtoms
