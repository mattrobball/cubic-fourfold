module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.projective_bundle_base_change

@[expose] public section
open AlgebraicGeometry CategoryTheory
universe u
namespace HodgeAtoms

/-- Smoothness of a projective-bundle projection can be checked on the base. -/
@[blueprint "projective_bundle_smooth_local_target"]
theorem projectiveBundle_smooth_local_target {Z : Scheme.{u}} (F : Z.Modules)
    [F.IsQuasicoherent] (n : ℕ)
    (h : ∀ z : Z, ∃ U : Z.Opens, z ∈ U ∧
      SmoothOfRelativeDimension n ((Scheme.Modules.restrictFunctor U.ι).obj F).projectiveBundleπ) :
    SmoothOfRelativeDimension n F.projectiveBundleπ := by
  letI : IsZariskiLocalAtTarget (@SmoothOfRelativeDimension n) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (P := @SmoothOfRelativeDimension n)
  letI : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension n) :=
    (show IsZariskiLocalAtTarget (@SmoothOfRelativeDimension n) from inferInstance).toRespects
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
  intro z
  obtain ⟨U, hz, hU⟩ := h z
  refine ⟨U, hz, ?_⟩
  let G := (Scheme.Modules.restrictFunctor U.ι).obj F
  letI : G.IsQuasicoherent := inferInstance
  have φ : G ≅ (Scheme.Modules.pullback U.ι).obj F :=
    (Scheme.Modules.restrictFunctorIsoPullback U.ι).app F
  obtain ⟨hG, e, he⟩ := HodgeAtoms.projective_bundle_base_change U.ι F G φ
  letI : G.IsQuasicoherent := hG
  have hpull : SmoothOfRelativeDimension n
      (CategoryTheory.Limits.pullback.snd F.projectiveBundleπ U.ι) := by
    let α : Arrow.mk G.projectiveBundleπ ≅
        Arrow.mk (CategoryTheory.Limits.pullback.snd F.projectiveBundleπ U.ι) :=
      Arrow.isoMk e (Iso.refl _) (by simpa using he)
    exact (MorphismProperty.arrow_mk_iso_iff (@SmoothOfRelativeDimension n) α).mp hU
  have hrestrict : SmoothOfRelativeDimension n (F.projectiveBundleπ ∣_ U) := by
    let h := (AlgebraicGeometry.isPullback_morphismRestrict F.projectiveBundleπ U).flip
    let α : Arrow.mk (F.projectiveBundleπ ∣_ U) ≅
        Arrow.mk (CategoryTheory.Limits.pullback.snd F.projectiveBundleπ U.ι) :=
      Arrow.isoMk h.isoPullback (Iso.refl _) (by
        simpa using h.isoPullback_hom_snd)
    exact (MorphismProperty.arrow_mk_iso_iff (@SmoothOfRelativeDimension n) α).mpr hpull
  exact hrestrict
end HodgeAtoms
