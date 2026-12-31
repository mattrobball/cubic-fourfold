module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualPullbackIsoOfIso.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.nativeInclBaseChangeSquare
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalInclPullbackMono
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_cartesian_square

/-!
# Tautological lines at sections related by an isomorphism of modules

For finite locally free sheaves `E`, `E'` on one scheme `T` and an isomorphism `θ : E' ≅ E`,
let `k : P(E'^∨) ⟶ P(E^∨)` be the projective-bundle map over `𝟙 T` of the dual of `θ`. For
sections `σ` of `P(E^∨)` and `σ'` of `P(E'^∨)` with `σ = σ' ≫ k`, the pullbacks of the
tautological lines are isomorphic, compatibly with the tautological inclusions into `E` and `E'`
and with `θ`.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {T : Scheme.{u}}

/-- Along the identity, the dual base-change isomorphism of `𝟙^* E ≅ E ≅ E'` (the second map the
inverse of `θ : E' ≅ E`) is the identity comparison followed by the dual of `θ`. -/
theorem dualPullbackIsoOfIso_pullbackId_trans_symm (E E' : FiniteLocallyFreeSheaf T)
    (θ : E' ≅ E) :
    dualPullbackIsoOfIso (𝟙 T) E E' ((FiniteLocallyFreeSheaf.pullbackId T).app E ≪≫ θ.symm) =
      (Scheme.Modules.pullbackId T).app
        (FiniteLocallyFreeSheaf.dualFunctor.obj (Opposite.op E)).obj ≪≫
        (Scheme.Modules.isFiniteLocallyFree T).ι.mapIso
          (FiniteLocallyFreeSheaf.dualFunctor.mapIso θ.op) := by
  have key : (FiniteLocallyFreeSheaf.pullbackDualIso (𝟙 T) E).hom ≫
      FiniteLocallyFreeSheaf.dualFunctor.map
        (((FiniteLocallyFreeSheaf.pullbackId T).app E ≪≫ θ.symm).inv.op) =
      (FiniteLocallyFreeSheaf.pullbackId T).hom.app E.dual ≫
        FiniteLocallyFreeSheaf.dualFunctor.map θ.hom.op := by
    rw [Iso.trans_inv, Iso.symm_inv, Iso.app_inv, op_comp, Functor.map_comp]
    exact (Category.assoc _ _ _).symm.trans
      (FiniteLocallyFreeSheaf.pullbackDualIso_hom_id_assoc E _)
  have key' : (FiniteLocallyFreeSheaf.pullbackDualIso (𝟙 T) E).hom.hom ≫
      (FiniteLocallyFreeSheaf.dualFunctor.map
        (((FiniteLocallyFreeSheaf.pullbackId T).app E ≪≫ θ.symm).inv.op)).hom =
      ((FiniteLocallyFreeSheaf.pullbackId T).hom.app E.dual).hom ≫
        (FiniteLocallyFreeSheaf.dualFunctor.map θ.hom.op).hom :=
    congrArg (fun m => m.hom) key
  simp only [FiniteLocallyFreeSheaf.dualFunctor_map_hom, Quiver.Hom.unop_op,
    FiniteLocallyFreeSheaf.pullbackId_app_hom_hom] at key'
  apply Iso.ext
  rw [dualPullbackIsoOfIso_hom]
  show eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 T) E.dual).symm ≫
      (FiniteLocallyFreeSheaf.pullbackDualIso (𝟙 T) E).hom.hom ≫
      (MonoidalClosed.pre
        (((FiniteLocallyFreeSheaf.pullbackId T).app E ≪≫ θ.symm).inv.hom)).app
        (MonoidalCategoryStruct.tensorUnit T.Modules) =
    (Scheme.Modules.pullbackId T).hom.app E.dual.obj ≫
      (MonoidalClosed.pre θ.hom.hom).app (MonoidalCategoryStruct.tensorUnit T.Modules)
  calc eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 T) E.dual).symm ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso (𝟙 T) E).hom.hom ≫
        (MonoidalClosed.pre
          (((FiniteLocallyFreeSheaf.pullbackId T).app E ≪≫ θ.symm).inv.hom)).app
          (MonoidalCategoryStruct.tensorUnit T.Modules)
      = eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 T) E.dual).symm ≫
          ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 T) E.dual) ≫
            (Scheme.Modules.pullbackId T).hom.app E.dual.obj) ≫
            (MonoidalClosed.pre θ.hom.hom).app
              (MonoidalCategoryStruct.tensorUnit T.Modules)) :=
        congrArg (fun x => eqToHom
          (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 T) E.dual).symm ≫ x) key'
    _ = (Scheme.Modules.pullbackId T).hom.app E.dual.obj ≫
          (MonoidalClosed.pre θ.hom.hom).app
            (MonoidalCategoryStruct.tensorUnit T.Modules) := by
        simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.assoc]

/-- The projective-bundle map over `𝟙 T` of the dual of `θ`, written with the identity
comparison, is the canonical map `FFt[𝟙, E, E', 𝟙^* E ≅ E ≅ E']`. -/
theorem projectiveBundleMap_pullbackId_dual_eq (E E' : FiniteLocallyFreeSheaf T)
    (θ : E' ≅ E) :
    @Scheme.Modules.projectiveBundleMap.{u} T T (𝟙 T)
        (dualQuasicoherent E).obj (dualQuasicoherent E').obj
        (dualQuasicoherent E).property (dualQuasicoherent E').property
        ((Scheme.Modules.pullbackId T).app (dualQuasicoherent E).obj ≪≫
          (Scheme.Modules.isFiniteLocallyFree T).ι.mapIso
            (FiniteLocallyFreeSheaf.dualFunctor.mapIso θ.op)).hom
        (@IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_hom _)) =
      @Scheme.Modules.projectiveBundleMap.{u} T T (𝟙 T)
        (dualQuasicoherent E).obj (dualQuasicoherent E').obj
        (dualQuasicoherent E).property (dualQuasicoherent E').property
        (dualPullbackIsoOfIso (𝟙 T) E E'
          ((FiniteLocallyFreeSheaf.pullbackId T).app E ≪≫ θ.symm)).hom
        (@IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_hom _)) := by
  have h := dualPullbackIsoOfIso_pullbackId_trans_symm E E' θ
  congr 1
  exact (congrArg Iso.hom h).symm

/-- The isomorphism of pulled-back tautological lines at sections `σ` of `P(E^∨)` and `σ'` of
`P(E'^∨)` with `σ = σ' ≫ k`, where `k` is the projective-bundle map over `𝟙 T` of the dual of
`θ : E' ≅ E`. -/
noncomputable def sectionLineBaseChange (E E' : FiniteLocallyFreeSheaf T) (θ : E' ≅ E)
    (σ : T ⟶ Scheme.Modules.projectiveBundle (dualQuasicoherent E).obj)
    (σ' : T ⟶ Scheme.Modules.projectiveBundle (dualQuasicoherent E').obj)
    (hbc : σ = σ' ≫ @Scheme.Modules.projectiveBundleMap.{u} T T (𝟙 T)
        (dualQuasicoherent E).obj (dualQuasicoherent E').obj
        (dualQuasicoherent E).property (dualQuasicoherent E').property
        ((Scheme.Modules.pullbackId T).app (dualQuasicoherent E).obj ≪≫
          (Scheme.Modules.isFiniteLocallyFree T).ι.mapIso
            (FiniteLocallyFreeSheaf.dualFunctor.mapIso θ.op)).hom
        (@IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_hom _))) :
    (FiniteLocallyFreeSheaf.pullback σ).obj
        ((InvertibleSheaf.toFiniteLocallyFree _).obj
          (schemeTautologicalLine (dualQuasicoherent E))) ≅
      (FiniteLocallyFreeSheaf.pullback σ').obj
        ((InvertibleSheaf.toFiniteLocallyFree _).obj
          (schemeTautologicalLine (dualQuasicoherent E'))) :=
  (FiniteLocallyFreeSheaf.pullbackId T).symm.app _ ≪≫
    (FiniteLocallyFreeSheaf.pullbackComp (𝟙 T) σ).app _ ≪≫
    eqToIso (congrArg (fun k => (FiniteLocallyFreeSheaf.pullback k).obj
        ((InvertibleSheaf.toFiniteLocallyFree _).obj
          (schemeTautologicalLine (dualQuasicoherent E))))
      ((Category.id_comp σ).trans
        (hbc.trans (congrArg (σ' ≫ ·) (projectiveBundleMap_pullbackId_dual_eq E E' θ))))) ≪≫
    (FiniteLocallyFreeSheaf.pullbackComp σ' _).symm.app _ ≪≫
    (FiniteLocallyFreeSheaf.pullback σ').mapIso
      (schemeTautologicalLineBaseChange (𝟙 T) (dualQuasicoherent E) (dualQuasicoherent E')
        (dualPullbackIsoOfIso (𝟙 T) E E'
          ((FiniteLocallyFreeSheaf.pullbackId T).app E ≪≫ θ.symm)))

/-- The forward morphism of `sectionLineBaseChange` is the composite of the identity
comparison, pullback composition, the section-factorization congruence, and the pulled-back
scheme tautological line base change. -/
theorem sectionLineBaseChange_hom (E E' : FiniteLocallyFreeSheaf T) (θ : E' ≅ E)
    (σ : T ⟶ Scheme.Modules.projectiveBundle (dualQuasicoherent E).obj)
    (σ' : T ⟶ Scheme.Modules.projectiveBundle (dualQuasicoherent E').obj)
    (hbc : σ = σ' ≫ @Scheme.Modules.projectiveBundleMap.{u} T T (𝟙 T)
        (dualQuasicoherent E).obj (dualQuasicoherent E').obj
        (dualQuasicoherent E).property (dualQuasicoherent E').property
        ((Scheme.Modules.pullbackId T).app (dualQuasicoherent E).obj ≪≫
          (Scheme.Modules.isFiniteLocallyFree T).ι.mapIso
            (FiniteLocallyFreeSheaf.dualFunctor.mapIso θ.op)).hom
        (@IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_hom _))) :
    (sectionLineBaseChange E E' θ σ σ' hbc).hom =
      (FiniteLocallyFreeSheaf.pullbackId T).inv.app _ ≫
        (FiniteLocallyFreeSheaf.pullbackComp (𝟙 T) σ).hom.app _ ≫
        eqToHom (congrArg (fun k => (FiniteLocallyFreeSheaf.pullback k).obj
            ((InvertibleSheaf.toFiniteLocallyFree _).obj
              (schemeTautologicalLine (dualQuasicoherent E))))
          ((Category.id_comp σ).trans
            (hbc.trans (congrArg (σ' ≫ ·) (projectiveBundleMap_pullbackId_dual_eq E E' θ))))) ≫
        (FiniteLocallyFreeSheaf.pullbackComp σ' _).inv.app _ ≫
        (FiniteLocallyFreeSheaf.pullback σ').map
          (schemeTautologicalLineBaseChange (𝟙 T) (dualQuasicoherent E) (dualQuasicoherent E')
            (dualPullbackIsoOfIso (𝟙 T) E E'
              ((FiniteLocallyFreeSheaf.pullbackId T).app E ≪≫ θ.symm))).hom := by rfl

/-- The line isomorphism `sectionLineBaseChange` intertwines the pulled-back tautological
inclusions into `E` and `E'`, up to `θ : E' ≅ E`. -/
theorem sectionLineBaseChange_incl (E E' : FiniteLocallyFreeSheaf T) (θ : E' ≅ E)
    (σ : T ⟶ Scheme.Modules.projectiveBundle (dualQuasicoherent E).obj)
    (σ' : T ⟶ Scheme.Modules.projectiveBundle (dualQuasicoherent E').obj)
    (hσ : σ ≫ Scheme.Modules.projectiveBundleπ (dualQuasicoherent E).obj = 𝟙 T)
    (hσ' : σ' ≫ Scheme.Modules.projectiveBundleπ (dualQuasicoherent E').obj = 𝟙 T)
    (hbc : σ = σ' ≫ @Scheme.Modules.projectiveBundleMap.{u} T T (𝟙 T)
        (dualQuasicoherent E).obj (dualQuasicoherent E').obj
        (dualQuasicoherent E).property (dualQuasicoherent E').property
        ((Scheme.Modules.pullbackId T).app (dualQuasicoherent E).obj ≪≫
          (Scheme.Modules.isFiniteLocallyFree T).ι.mapIso
            (FiniteLocallyFreeSheaf.dualFunctor.mapIso θ.op)).hom
        (@IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_hom _))) :
    (sectionLineBaseChange E E' θ σ σ' hbc).hom.hom ≫
        (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj σ' _) ≫
          (Scheme.Modules.pullback σ').map (schemeTautologicalIncl E') ≫
          (Scheme.Modules.pullbackComp σ'
            (Scheme.Modules.projectiveBundleπ (dualQuasicoherent E').obj)).hom.app E'.obj ≫
          (Scheme.Modules.pullbackCongr hσ').hom.app E'.obj ≫
          (Scheme.Modules.pullbackId T).hom.app E'.obj) ≫ θ.hom.hom =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj σ _) ≫
        (Scheme.Modules.pullback σ).map (schemeTautologicalIncl E) ≫
        (Scheme.Modules.pullbackComp σ
          (Scheme.Modules.projectiveBundleπ (dualQuasicoherent E).obj)).hom.app E.obj ≫
        (Scheme.Modules.pullbackCongr hσ).hom.app E.obj ≫
        (Scheme.Modules.pullbackId T).hom.app E.obj := by
  obtain ⟨iE, -, -, hiE, -, -⟩ := schemeTautologicalIncl_flf E
  obtain ⟨iE', -, -, hiE', -, -⟩ := schemeTautologicalIncl_flf E'
  let e : (FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E ≅ E' :=
    (FiniteLocallyFreeSheaf.pullbackId T).app E ≪≫ θ.symm
  let π := Scheme.Modules.projectiveBundleπ (dualQuasicoherent E).obj
  let π' := Scheme.Modules.projectiveBundleπ (dualQuasicoherent E').obj
  let b := @Scheme.Modules.projectiveBundleMap.{u} T T (𝟙 T)
    (dualQuasicoherent E).obj (dualQuasicoherent E').obj
    (dualQuasicoherent E).property (dualQuasicoherent E').property
    (dualPullbackIsoOfIso (𝟙 T) E E' e).hom (@IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_hom _))
  have hb : b ≫ π = π' ≫ 𝟙 T :=
    (projectiveBundleMap_ofIso_isPullback (𝟙 T) (dualQuasicoherent E).obj
      (dualQuasicoherent E').obj (dualPullbackIsoOfIso (𝟙 T) E E' e)).w
  have hbc' : σ' ≫ b = 𝟙 T ≫ σ :=
    ((congrArg (σ' ≫ ·) (projectiveBundleMap_pullbackId_dual_eq E E' θ)).symm.trans
      hbc.symm).trans (Category.id_comp σ).symm
  have hsquare := schemeInclSquare (𝟙 T) E E' e hb iE hiE iE' hiE'
  let LE := (InvertibleSheaf.toFiniteLocallyFree _).obj
    (schemeTautologicalLine (dualQuasicoherent E))
  let LE' := (InvertibleSheaf.toFiniteLocallyFree _).obj
    (schemeTautologicalLine (dualQuasicoherent E'))
  have hn := nativeIncl_homMk_eq π σ hσ E LE (schemeTautologicalIncl E) iE hiE _ rfl
  have hn' := nativeIncl_homMk_eq π' σ' hσ' E' LE' (schemeTautologicalIncl E') iE' hiE' _ rfl
  have key := nativeInclBaseChangeSquare (𝟙 T) π π' b σ σ' hσ hσ' hb hbc' e.hom iE iE'
    (schemeTautologicalLineBaseChange (𝟙 T) (dualQuasicoherent E) (dualQuasicoherent E')
      (dualPullbackIsoOfIso (𝟙 T) E E' e)).hom hsquare _ rfl _ rfl _ rfl _ hn _ hn' _ rfl
  have hnat := (FiniteLocallyFreeSheaf.pullbackId T).inv.naturality
    (ObjectProperty.homMk (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj σ LE) ≫
      (Scheme.Modules.pullback σ).map (schemeTautologicalIncl E) ≫
      (Scheme.Modules.pullbackComp σ π).hom.app E.obj ≫
      (Scheme.Modules.pullbackCongr hσ).hom.app E.obj ≫
      (Scheme.Modules.pullbackId T).hom.app E.obj) :
        (FiniteLocallyFreeSheaf.pullback σ).obj LE ⟶ E)
  have hflf : (sectionLineBaseChange E E' θ σ σ' hbc).hom ≫
      (ObjectProperty.homMk (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj σ' LE') ≫
        (Scheme.Modules.pullback σ').map (schemeTautologicalIncl E') ≫
        (Scheme.Modules.pullbackComp σ' π').hom.app E'.obj ≫
        (Scheme.Modules.pullbackCongr hσ').hom.app E'.obj ≫
        (Scheme.Modules.pullbackId T).hom.app E'.obj) :
          (FiniteLocallyFreeSheaf.pullback σ').obj LE' ⟶ E') ≫ θ.hom =
      ObjectProperty.homMk (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj σ LE) ≫
        (Scheme.Modules.pullback σ).map (schemeTautologicalIncl E) ≫
        (Scheme.Modules.pullbackComp σ π).hom.app E.obj ≫
        (Scheme.Modules.pullbackCongr hσ).hom.app E.obj ≫
        (Scheme.Modules.pullbackId T).hom.app E.obj) := by
    have e1 : (sectionLineBaseChange E E' θ σ σ' hbc).hom =
        (FiniteLocallyFreeSheaf.pullbackId T).inv.app _ ≫
          ((FiniteLocallyFreeSheaf.pullbackComp (𝟙 T) σ).hom.app LE ≫
            eqToHom (congrArg (fun k => (FiniteLocallyFreeSheaf.pullback k).obj LE)
              hbc'.symm) ≫
            (FiniteLocallyFreeSheaf.pullbackComp σ' b).inv.app LE ≫
            (FiniteLocallyFreeSheaf.pullback σ').map
              (schemeTautologicalLineBaseChange (𝟙 T) (dualQuasicoherent E)
                (dualQuasicoherent E') (dualPullbackIsoOfIso (𝟙 T) E E' e)).hom) := rfl
    simp only [Functor.id_obj, Functor.id_map] at hnat
    rw [e1]
    simp only [Category.assoc]
    rw [reassoc_of% key, ← reassoc_of% hnat]
    simp only [e, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Category.assoc,
      Iso.inv_hom_id_app, Iso.inv_hom_id, Category.comp_id, Functor.id_obj]
  exact congrArg (fun m => m.hom) hflf

/-- The pulled-back tautological inclusion at a section is a monomorphism of modules. -/
theorem sectionIncl_mono (E : FiniteLocallyFreeSheaf T)
    (σ : T ⟶ Scheme.Modules.projectiveBundle (dualQuasicoherent E).obj)
    (hσ : σ ≫ Scheme.Modules.projectiveBundleπ (dualQuasicoherent E).obj = 𝟙 T) :
    Mono (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj σ
        ((InvertibleSheaf.toFiniteLocallyFree _).obj
          (schemeTautologicalLine (dualQuasicoherent E)))) ≫
      (Scheme.Modules.pullback σ).map (schemeTautologicalIncl E) ≫
      (Scheme.Modules.pullbackComp σ
        (Scheme.Modules.projectiveBundleπ (dualQuasicoherent E).obj)).hom.app E.obj ≫
      (Scheme.Modules.pullbackCongr hσ).hom.app E.obj ≫
      (Scheme.Modules.pullbackId T).hom.app E.obj) := by
  have h1 : Mono ((Scheme.Modules.pullback σ).map (schemeTautologicalIncl E)) :=
    schemeTautologicalIncl_pullback_mono E σ
  refine mono_comp' (IsIso.mono_of_iso _) (mono_comp' h1 (mono_comp' ?_ (mono_comp' ?_ ?_)))
  · exact IsIso.mono_of_iso (((Scheme.Modules.pullbackComp σ
      (Scheme.Modules.projectiveBundleπ (dualQuasicoherent E).obj)).app E.obj).hom)
  · exact IsIso.mono_of_iso (((Scheme.Modules.pullbackCongr hσ).app E.obj).hom)
  · exact IsIso.mono_of_iso (((Scheme.Modules.pullbackId T).app E.obj).hom)

end HodgeAtoms.Stack
