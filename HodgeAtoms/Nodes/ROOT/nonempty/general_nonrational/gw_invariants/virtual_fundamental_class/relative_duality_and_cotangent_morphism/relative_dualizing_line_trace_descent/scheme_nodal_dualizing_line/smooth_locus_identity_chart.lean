module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra.regular_closed_immersion
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import Oka.Algebra.Category.ModuleCat.Sheaf.Free
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra.regular_closed_immersion.api.identity

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms

/-- The relative smooth locus admits the identity as its regular ambient immersion, with
ambient relative dimension one and conormal rank zero. -/
@[blueprint "smooth_locus_identity_chart"]
theorem smoothLocus_identityChartData {S C : Scheme.{u}} (f : C ⟶ S)
    [TauCeti.AlgebraicGeometry.PrestableFamily f] :
    let V := f.smoothLocus
    SmoothOfRelativeDimension 1 (V.ι ≫ f) ∧
      ∃ h : IsRegularClosedImmersion (𝟙 V.toScheme),
        ∀ x : V.toScheme, ∃ U : V.toScheme.Opens, x ∈ U ∧
          Nonempty (SheafOfModules.free (R := V.toScheme.ringCatSheaf.over U)
              (ULift.{u} (Fin (1 - 1))) ≅
            ((@Scheme.Hom.conormal _ _ (𝟙 V.toScheme) (@IsImmersion.instOfIsClosedImmersion _ _ _ h.1)).obj).over U) := by
  let V := f.smoothLocus
  have hSmooth : SmoothOfRelativeDimension 1 (V.ι ≫ f) := by
    infer_instance
  have hRegular : IsRegularClosedImmersion (𝟙 V.toScheme) := by
    exact isRegularClosedImmersion_id V.toScheme
  refine ⟨hSmooth, hRegular, ?_⟩
  intro x
  refine ⟨⊤, by simp, ?_⟩
  have h0 : IsZero ((Scheme.Hom.conormal (𝟙 V.toScheme)).obj) :=
    Scheme.Hom.isZero_conormal_obj (𝟙 V.toScheme)
  have hRestrict : IsZero ((Scheme.Modules.restrictFunctor (⊤ : V.toScheme.Opens).ι).obj
      ((Scheme.Hom.conormal (𝟙 V.toScheme)).obj)) :=
    Functor.map_isZero (Scheme.Modules.restrictFunctor _) h0
  have hEquiv : IsZero ((Scheme.Modules.overEquiv (⊤ : V.toScheme.Opens)).functor.obj
      ((Scheme.Hom.conormal (𝟙 V.toScheme)).obj.over (⊤ : V.toScheme.Opens))) :=
    hRestrict.of_iso ((Scheme.Modules.overFunctorEquiv (⊤ : V.toScheme.Opens)).app _)
  have hInv : IsZero ((Scheme.Modules.overEquiv (⊤ : V.toScheme.Opens)).inverse.obj
      ((Scheme.Modules.overEquiv (⊤ : V.toScheme.Opens)).functor.obj
        ((Scheme.Hom.conormal (𝟙 V.toScheme)).obj.over (⊤ : V.toScheme.Opens)))) :=
    Functor.map_isZero _ hEquiv
  have hConormal : IsZero (((@Scheme.Hom.conormal _ _ (𝟙 V.toScheme)
      (@IsImmersion.instOfIsClosedImmersion _ _ _ hRegular.1)).obj).over ⊤) :=
    hInv.of_iso ((Scheme.Modules.overEquiv (⊤ : V.toScheme.Opens)).unitIso.app _)
  have hFree : IsZero (SheafOfModules.free
      (R := V.toScheme.ringCatSheaf.over ⊤) (ULift.{u} (Fin (1 - 1)))) := by
    letI : IsEmpty (ULift.{u} (Fin (1 - 1))) := by simp
    exact SheafOfModules.isZero_free_of_isEmpty _
  exact ⟨IsZero.iso hFree hConormal⟩

end HodgeAtoms
