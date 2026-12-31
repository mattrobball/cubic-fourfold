module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.closed_immersion_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.projective_bundle_base_change
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.LocalTriviality
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- The projective-bundle projection `P(L) ⟶ X` of any invertible sheaf `L` on a scheme `X` is an
isomorphism. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.invertible_sheaf_projective_bundle_pi_is_iso"]
theorem invertibleSheaf_projectiveBundleπ_isIso
    {X : Scheme.{u}} (L : InvertibleSheaf X) :
    IsIso L.obj.projectiveBundleπ := by
  have : TauCeti.SheafOfModules.IsInvertible.{u} L.obj := L.property
  let t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible.{u} L.obj
  change MorphismProperty.isomorphisms Scheme L.obj.projectiveBundleπ
  have hcov : ⨆ i : t.I, t.X i = ⊤ := by
    rw [eq_top_iff]
    intro x hx
    obtain ⟨V, hV, ⟨i, ⟨hi⟩⟩, hxV⟩ := t.coversTop ⊤ x hx
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, leOfHom hi hxV⟩
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := .isomorphisms Scheme) t.X hcov]
  intro i
  let U : X.Opens := t.X i
  let eUnitOver : (SheafOfModules.overFunctor X.ringCatSheaf U).obj
      (SheafOfModules.unit X.ringCatSheaf) ≅ L.obj.over U :=
    (TauCeti.SheafOfModules.freePUnitIsoUnit (X.ringCatSheaf.over U)).symm ≪≫ t.iso i
  let ePull : SheafOfModules.unit (U : Scheme).ringCatSheaf ≅
      (Scheme.Modules.pullback U.ι).obj L.obj :=
    (Scheme.Modules.pullbackObjUnitIso U.ι).symm ≪≫
      ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app
        (SheafOfModules.unit X.ringCatSheaf)).symm ≪≫
      ((Scheme.Modules.overFunctorEquiv U).app (SheafOfModules.unit X.ringCatSheaf)).symm ≪≫
      (Scheme.Modules.overEquiv U).functor.mapIso eUnitOver ≪≫
      (Scheme.Modules.overFunctorEquiv U).app L.obj ≪≫
      (Scheme.Modules.restrictFunctorIsoPullback U.ι).app L.obj
  obtain ⟨hqc, eBC, hBC⟩ := HodgeAtoms.projective_bundle_base_change U.ι L.obj
    (SheafOfModules.unit (U : Scheme).ringCatSheaf) ePull
  obtain ⟨hqc', hIsoU⟩ := structure_sheaf_projective_bundle_projection_is_iso (U : Scheme)
  have hqc_eq : hqc = hqc' := Subsingleton.elim _ _
  subst hqc_eq
  have hIsoPB : IsIso (pullback.snd L.obj.projectiveBundleπ U.ι) := by
    have h : eBC.hom ≫ pullback.snd L.obj.projectiveBundleπ U.ι =
        @Scheme.Modules.projectiveBundleπ (U : Scheme)
          (SheafOfModules.unit (U : Scheme).ringCatSheaf) hqc := hBC
    have : IsIso (eBC.hom ≫ pullback.snd L.obj.projectiveBundleπ U.ι) := by
      rw [h]; exact hIsoU
    exact IsIso.of_isIso_comp_left eBC.hom (pullback.snd L.obj.projectiveBundleπ U.ι)
  have hpb1 : IsPullback (pullback.fst L.obj.projectiveBundleπ U.ι)
      (pullback.snd L.obj.projectiveBundleπ U.ι) L.obj.projectiveBundleπ U.ι :=
    IsPullback.of_hasPullback _ _
  have hpb2 := isPullback_morphismRestrict L.obj.projectiveBundleπ U
  exact (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms Scheme)
    (Arrow.isoMk (hpb1.isoIsPullback _ _ hpb2.flip) (Iso.refl _)
      ((hpb1.isoIsPullback_hom_snd _ _ hpb2.flip).trans (Category.comp_id _).symm))).mp hIsoPB

end HodgeAtoms
