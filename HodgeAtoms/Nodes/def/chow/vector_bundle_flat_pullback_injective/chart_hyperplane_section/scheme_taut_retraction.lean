module

public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.scheme_retraction
public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.flf_dual_retraction
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeDegreeOneQuotientEqQuasicoherent
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.scheme_tautological_quotient_epi
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeQuasicoherentDegreeOneQuotient.api

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- Pure scheme-level local retraction of the pullback of `schemeTautologicalIncl E_x` along any
morphism `s : T ⟶ P_T(E_x^∨)`, together with a local trivialization of `s^* 𝒪(-1)`. -/
theorem scheme_tautIncl_local_retraction {T : Scheme.{u}} (E_x : FiniteLocallyFreeSheaf T)
    (s : T ⟶ Scheme.Modules.projectiveBundle ((dualQuasicoherent E_x).obj : T.Modules))
    (p : T) :
    let π := Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E_x).obj : T.Modules)
    let L₀ : FiniteLocallyFreeSheaf _ :=
      (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine (dualQuasicoherent E_x))
    ∃ (W : TopologicalSpace.OpenNhds p)
      (_ : Nonempty ((Scheme.Modules.pullback (Scheme.Opens.ι W.val)).obj
          ((Scheme.Modules.pullback s).obj L₀.obj) ≅
        𝟙_ (Scheme.Opens.toScheme W.val).Modules))
      (ret : (Scheme.Modules.pullback (Scheme.Opens.ι W.val)).obj
          ((Scheme.Modules.pullback s).obj ((Scheme.Modules.pullback π).obj E_x.obj)) ⟶
        (Scheme.Modules.pullback (Scheme.Opens.ι W.val)).obj
          ((Scheme.Modules.pullback s).obj L₀.obj)),
      (Scheme.Modules.pullback (Scheme.Opens.ι W.val)).map
        ((Scheme.Modules.pullback s).map (schemeTautologicalIncl E_x)) ≫ ret = 𝟙 _ := by
  intro π L₀
  obtain ⟨inclf, Qf, codIso, hincl, hQf, hdual⟩ := schemeTautologicalIncl_flf E_x
  haveI hqEpi : Epi (schemeDegreeOneQuotient E_x) := by
    rw [schemeDegreeOneQuotient_eq_quasicoherent]
    exact schemeTautologicalQuotient_epi (dualQuasicoherent E_x)
  haveI hQfEpi : Epi Qf.hom := by
    have hcomp : Epi (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E_x.dual).symm ≫ Qf.hom) := by
      rwa [hQf]
    exact @epi_of_epi _ _ _ _ _ (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E_x.dual).symm)
      Qf.hom hcomp
  let O1₀ : FiniteLocallyFreeSheaf _ :=
    (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalO1 (dualQuasicoherent E_x))
  let M₀ : FiniteLocallyFreeSheaf _ := (FiniteLocallyFreeSheaf.pullback π).obj E_x
  let D₀ : FiniteLocallyFreeSheaf _ := (FiniteLocallyFreeSheaf.pullback π).obj E_x.dual
  let sO1_inv := (InvertibleSheaf.pullback s).obj (schemeTautologicalO1 (dualQuasicoherent E_x))
  let e_sO1 : (Scheme.Modules.pullback s).obj O1₀.obj ≅ sO1_inv.obj :=
    eqToIso (InvertibleSheaf.pullback_obj_obj s (schemeTautologicalO1 (dualQuasicoherent E_x))).symm
  let sQ : (Scheme.Modules.pullback s).obj D₀.obj ⟶ sO1_inv.obj :=
    (Scheme.Modules.pullback s).map Qf.hom ≫ e_sO1.hom
  haveI hsQ_epi : Epi sQ := by
    haveI : Epi ((Scheme.Modules.pullback s).map Qf.hom) := schemeModulesPullback_map_epi s Qf.hom
    haveI : Epi e_sO1.hom := IsIso.epi_of_iso e_sO1.hom
    exact epi_comp _ _
  obtain ⟨W, ⟨eO1⟩, sec, hsec⟩ := scheme_epi_local_retraction sO1_inv.property sQ p
  let TW := Scheme.Opens.toScheme W.val
  let j : TW ⟶ Scheme.Modules.projectiveBundle ((dualQuasicoherent E_x).obj : T.Modules) :=
    Scheme.Opens.ι W.val ≫ s
  let isoO1 : ((FiniteLocallyFreeSheaf.pullback j).obj O1₀).obj ≅
      (Scheme.Modules.pullback (Scheme.Opens.ι W.val)).obj sO1_inv.obj :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj j O1₀) ≪≫
      ((Scheme.Modules.pullbackComp (Scheme.Opens.ι W.val) s).app O1₀.obj).symm ≪≫
      (Scheme.Modules.pullback (Scheme.Opens.ι W.val)).mapIso e_sO1
  let isoD : ((FiniteLocallyFreeSheaf.pullback j).obj D₀).obj ≅
      (Scheme.Modules.pullback (Scheme.Opens.ι W.val)).obj ((Scheme.Modules.pullback s).obj D₀.obj) :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj j D₀) ≪≫
      ((Scheme.Modules.pullbackComp (Scheme.Opens.ι W.val) s).app D₀.obj).symm
  let wSec : (FiniteLocallyFreeSheaf.pullback j).obj O1₀ ⟶
      (FiniteLocallyFreeSheaf.pullback j).obj D₀ :=
    ObjectProperty.homMk (isoO1.hom ≫ sec ≫ isoD.inv)
  have hwSec : wSec ≫ (FiniteLocallyFreeSheaf.pullback j).map Qf = 𝟙 _ := by
    apply ObjectProperty.hom_ext
    change (isoO1.hom ≫ sec ≫ isoD.inv) ≫ ((FiniteLocallyFreeSheaf.pullback j).map Qf).hom = 𝟙 _
    have hnat : isoD.inv ≫ ((FiniteLocallyFreeSheaf.pullback j).map Qf).hom =
        (Scheme.Modules.pullback (Scheme.Opens.ι W.val)).map sQ ≫ isoO1.inv := by
      dsimp [isoD, isoO1, sQ]
      simp only [Category.assoc]
      have h1 : eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj j D₀).symm ≫
          ((FiniteLocallyFreeSheaf.pullback j).map Qf).hom =
          (Scheme.Modules.pullback j).map Qf.hom ≫
            eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj j O1₀).symm := by
        rw [FiniteLocallyFreeSheaf.pullback_map_hom]
        simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [h1, ← Category.assoc ((Scheme.Modules.pullbackComp (Scheme.Opens.ι W.val) s).hom.app D₀.obj)]
      rw [← (Scheme.Modules.pullbackComp (Scheme.Opens.ι W.val) s).hom.naturality Qf.hom]
      have hmap : (Scheme.Modules.pullback (Scheme.Opens.ι W.val)).map
            ((Scheme.Modules.pullback s).map Qf.hom ≫ e_sO1.hom) ≫
          (Scheme.Modules.pullback (Scheme.Opens.ι W.val)).map e_sO1.inv =
          (Scheme.Modules.pullback (Scheme.Opens.ι W.val)).map
            ((Scheme.Modules.pullback s).map Qf.hom) := by
        rw [← (Scheme.Modules.pullback (Scheme.Opens.ι W.val)).map_comp,
          Category.assoc, e_sO1.hom_inv_id, Category.comp_id]
      rw [← Category.assoc ((Scheme.Modules.pullback (Scheme.Opens.ι W.val)).map _),
        hmap, Category.assoc]
      rfl
    rw [Category.assoc, Category.assoc, hnat, ← Category.assoc sec, hsec, Category.id_comp,
      isoO1.hom_inv_id]
  obtain ⟨eWL, wRet, hwRet⟩ := flf_pullback_retraction_of_dual_section j inclf Qf
    (FiniteLocallyFreeSheaf.pullbackDualIso π E_x) codIso hdual wSec hwSec (isoO1 ≪≫ eO1)
  let isoL_src : (Scheme.Modules.pullback (Scheme.Opens.ι W.val)).obj
      ((Scheme.Modules.pullback s).obj L₀.obj) ≅
      ((FiniteLocallyFreeSheaf.pullback j).obj L₀).obj :=
    (Scheme.Modules.pullbackComp (Scheme.Opens.ι W.val) s).app L₀.obj ≪≫
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj j L₀).symm
  let isoM_tgt : ((FiniteLocallyFreeSheaf.pullback j).obj M₀).obj ≅
      (Scheme.Modules.pullback (Scheme.Opens.ι W.val)).obj
        ((Scheme.Modules.pullback s).obj ((Scheme.Modules.pullback π).obj E_x.obj)) :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj j M₀) ≪≫
      ((Scheme.Modules.pullbackComp (Scheme.Opens.ι W.val) s).app M₀.obj).symm ≪≫
      (Scheme.Modules.pullback (Scheme.Opens.ι W.val)).mapIso
        ((Scheme.Modules.pullback s).mapIso (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj π E_x)))
  refine ⟨W, ⟨isoL_src ≪≫ eWL⟩, isoM_tgt.inv ≫ wRet.hom ≫ isoL_src.inv, ?_⟩
  have hincl_eq : (Scheme.Modules.pullback (Scheme.Opens.ι W.val)).map
      ((Scheme.Modules.pullback s).map (schemeTautologicalIncl E_x)) =
      isoL_src.hom ≫ ((FiniteLocallyFreeSheaf.pullback j).map inclf).hom ≫ isoM_tgt.hom := by
    dsimp [isoL_src, isoM_tgt]
    rw [FiniteLocallyFreeSheaf.pullback_map_hom, ← hincl]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, Functor.map_comp]
    rw [← Category.assoc ((Scheme.Modules.pullbackComp (Scheme.Opens.ι W.val) s).hom.app L₀.obj)]
    rw [← (Scheme.Modules.pullbackComp (Scheme.Opens.ι W.val) s).hom.naturality inclf.hom]
    rw [Category.assoc ((Scheme.Modules.pullback s ⋙ Scheme.Modules.pullback (Scheme.Opens.ι W.val)).map _)]
    rw [Iso.hom_inv_id_app_assoc]
    rfl
  have hwRet_hom : ((FiniteLocallyFreeSheaf.pullback j).map inclf).hom ≫ wRet.hom = 𝟙 _ := by
    have := congrArg (fun f => f.hom) hwRet
    simpa using this
  rw [hincl_eq]
  calc (isoL_src.hom ≫ ((FiniteLocallyFreeSheaf.pullback j).map inclf).hom ≫ isoM_tgt.hom) ≫
          (isoM_tgt.inv ≫ wRet.hom ≫ isoL_src.inv)
      = isoL_src.hom ≫ (((FiniteLocallyFreeSheaf.pullback j).map inclf).hom ≫
          (isoM_tgt.hom ≫ isoM_tgt.inv) ≫ wRet.hom) ≫ isoL_src.inv := by
          simp only [Category.assoc]
    _ = isoL_src.hom ≫ (((FiniteLocallyFreeSheaf.pullback j).map inclf).hom ≫ wRet.hom) ≫
          isoL_src.inv := by rw [isoM_tgt.hom_inv_id, Category.id_comp]
    _ = isoL_src.hom ≫ 𝟙 _ ≫ isoL_src.inv := by rw [hwRet_hom]
    _ = 𝟙 _ := by rw [Category.id_comp, isoL_src.hom_inv_id]

end HodgeAtoms.Stack
