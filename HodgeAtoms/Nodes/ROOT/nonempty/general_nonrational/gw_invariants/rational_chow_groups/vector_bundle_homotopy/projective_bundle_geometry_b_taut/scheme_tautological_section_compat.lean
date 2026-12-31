module

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_b_taut.scheme_tautological_core
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- Pulling back the tautological base-change square at `𝟙 T` along sections `s'` of
`P(E'^∨)` and `s = s' ≫ k` of `P(E^∨)`, where `k` is the projective-bundle map of
`dualPullbackIsoOfIso (𝟙 T) E E'` for the comparison `(pullbackId T).app E ≪≫ θ.symm`,
yields an isomorphism `s^* 𝒪(-1) ≅ s'^* 𝒪(-1)` intertwining the pulled-back tautological
inclusions through `θ : E' ≅ E`. Proved from `schemeInclSquare` at `g := 𝟙 T` via
`section_pullback_core_flf` via `schemeTautologicalIncl_baseChange`. -/
theorem schemeTautologicalLineBaseChange_section_compat
    {T : Scheme.{u}} (E E' : FiniteLocallyFreeSheaf T) (θ : E' ≅ E)
    (s' : T ⟶ Scheme.Modules.projectiveBundle ((dualQuasicoherent E').obj : T.Modules))
    (hs' : s' ≫ Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E').obj : T.Modules) = 𝟙 T)
    (s : T ⟶ Scheme.Modules.projectiveBundle ((dualQuasicoherent E).obj : T.Modules))
    (hs : s ≫ Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E).obj : T.Modules) = 𝟙 T)
    (hsk : s = s' ≫ @Scheme.Modules.projectiveBundleMap.{u} T T (𝟙 T)
      (dualQuasicoherent E).obj (dualQuasicoherent E').obj
      (dualQuasicoherent E).property (dualQuasicoherent E').property
      (dualPullbackIsoOfIso (𝟙 T) E E'
        ((FiniteLocallyFreeSheaf.pullbackId T).app E ≪≫ θ.symm)).hom
      (IsIso.epi_of_iso (dualPullbackIsoOfIso (𝟙 T) E E'
        ((FiniteLocallyFreeSheaf.pullbackId T).app E ≪≫ θ.symm)).hom)) :
    let D := dualQuasicoherent E
    let D' := dualQuasicoherent E'
    let π := Scheme.Modules.projectiveBundleπ (D.obj : T.Modules)
    let π' := Scheme.Modules.projectiveBundleπ (D'.obj : T.Modules)
    ∃ η : (FiniteLocallyFreeSheaf.pullback s).obj
        ((InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine D)) ≅
      (FiniteLocallyFreeSheaf.pullback s').obj
        ((InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine D')),
      η.inv.hom ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s _) ≫
        (Scheme.Modules.pullback s).map (schemeTautologicalIncl E) ≫
        (Scheme.Modules.pullbackComp s π).hom.app E.obj ≫
        (Scheme.Modules.pullbackCongr hs).hom.app E.obj ≫
        (Scheme.Modules.pullbackId T).hom.app E.obj =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s' _) ≫
        (Scheme.Modules.pullback s').map (schemeTautologicalIncl E') ≫
        (Scheme.Modules.pullbackComp s' π').hom.app E'.obj ≫
        (Scheme.Modules.pullbackCongr hs').hom.app E'.obj ≫
        (Scheme.Modules.pullbackId T).hom.app E'.obj ≫
        θ.hom.hom := by
  subst hsk
  have hsq : @Scheme.Modules.projectiveBundleMap.{u} T T (𝟙 T)
        (dualQuasicoherent E).obj (dualQuasicoherent E').obj
        (dualQuasicoherent E).property (dualQuasicoherent E').property
        (dualPullbackIsoOfIso (𝟙 T) E E'
          ((FiniteLocallyFreeSheaf.pullbackId T).app E ≪≫ θ.symm)).hom
        (IsIso.epi_of_iso (dualPullbackIsoOfIso (𝟙 T) E E'
          ((FiniteLocallyFreeSheaf.pullbackId T).app E ≪≫ θ.symm)).hom) ≫
      Scheme.Modules.projectiveBundleπ (dualQuasicoherent E).obj =
    Scheme.Modules.projectiveBundleπ (dualQuasicoherent E').obj ≫ 𝟙 T :=
    (projectiveBundleMap_ofIso_isPullback (𝟙 T) (dualQuasicoherent E).obj
      (dualQuasicoherent E').obj (dualPullbackIsoOfIso (𝟙 T) E E'
        ((FiniteLocallyFreeSheaf.pullbackId T).app E ≪≫ θ.symm))).w
  have hiE : (ObjectProperty.homMk (schemeTautologicalIncl E ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj
          (Scheme.Modules.projectiveBundleπ (dualQuasicoherent E).obj) E).symm) :
      (InvertibleSheaf.toFiniteLocallyFree _).obj
          (schemeTautologicalLine (dualQuasicoherent E)) ⟶
        (FiniteLocallyFreeSheaf.pullback
          (Scheme.Modules.projectiveBundleπ (dualQuasicoherent E).obj)).obj E).hom ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj
        (Scheme.Modules.projectiveBundleπ (dualQuasicoherent E).obj) E) =
    schemeTautologicalIncl E := by
    simp
  have hiE' : (ObjectProperty.homMk (schemeTautologicalIncl E' ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj
          (Scheme.Modules.projectiveBundleπ (dualQuasicoherent E').obj) E').symm) :
      (InvertibleSheaf.toFiniteLocallyFree _).obj
          (schemeTautologicalLine (dualQuasicoherent E')) ⟶
        (FiniteLocallyFreeSheaf.pullback
          (Scheme.Modules.projectiveBundleπ (dualQuasicoherent E').obj)).obj E').hom ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj
        (Scheme.Modules.projectiveBundleπ (dualQuasicoherent E').obj) E') =
    schemeTautologicalIncl E' := by
    simp
  have hFLF := schemeInclSquare (𝟙 T) E E'
    ((FiniteLocallyFreeSheaf.pullbackId T).app E ≪≫ θ.symm) hsq _ hiE _ hiE'
  refine ⟨(FiniteLocallyFreeSheaf.pullbackComp s' (@Scheme.Modules.projectiveBundleMap.{u} T T (𝟙 T)
      (dualQuasicoherent E).obj (dualQuasicoherent E').obj
      (dualQuasicoherent E).property (dualQuasicoherent E').property
      (dualPullbackIsoOfIso (𝟙 T) E E'
        ((FiniteLocallyFreeSheaf.pullbackId T).app E ≪≫ θ.symm)).hom
      (IsIso.epi_of_iso (dualPullbackIsoOfIso (𝟙 T) E E'
        ((FiniteLocallyFreeSheaf.pullbackId T).app E ≪≫ θ.symm)).hom))).symm.app _ ≪≫
      (FiniteLocallyFreeSheaf.pullback s').mapIso
        (schemeTautologicalLineBaseChange (𝟙 T) (dualQuasicoherent E) (dualQuasicoherent E')
          (dualPullbackIsoOfIso (𝟙 T) E E'
            ((FiniteLocallyFreeSheaf.pullbackId T).app E ≪≫ θ.symm))), ?_⟩
  rw [← hiE, ← hiE']
  exact section_pullback_core_flf
    (Scheme.Modules.projectiveBundleπ (dualQuasicoherent E).obj)
    (Scheme.Modules.projectiveBundleπ (dualQuasicoherent E').obj)
    (@Scheme.Modules.projectiveBundleMap.{u} T T (𝟙 T)
      (dualQuasicoherent E).obj (dualQuasicoherent E').obj
      (dualQuasicoherent E).property (dualQuasicoherent E').property
      (dualPullbackIsoOfIso (𝟙 T) E E'
        ((FiniteLocallyFreeSheaf.pullbackId T).app E ≪≫ θ.symm)).hom
      (IsIso.epi_of_iso (dualPullbackIsoOfIso (𝟙 T) E E'
        ((FiniteLocallyFreeSheaf.pullbackId T).app E ≪≫ θ.symm)).hom))
    hsq s' hs' hs E E' θ
    ((FiniteLocallyFreeSheaf.pullbackId T).app E ≪≫ θ.symm) rfl _ _
    (schemeTautologicalLineBaseChange (𝟙 T) (dualQuasicoherent E) (dualQuasicoherent E')
      (dualPullbackIsoOfIso (𝟙 T) E E'
        ((FiniteLocallyFreeSheaf.pullbackId T).app E ≪≫ θ.symm))) _ _ hFLF

end HodgeAtoms.Stack
