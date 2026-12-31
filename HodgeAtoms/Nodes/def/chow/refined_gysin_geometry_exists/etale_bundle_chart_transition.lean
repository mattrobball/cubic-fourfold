module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.etale_chart_push
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.etale_conormal_pullback_aux
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.chart_section_transport
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.marked_section_cotangent_line.etale_module_realization_invertible_aux
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

/-!
# Étale chart naturality for `stackFLF_chartRealizationIso`

Naturality of the étale realization isomorphism `stackFLF_chartRealizationIso hY M` along a
morphism `g_et : src'.object ⟶ src.object` of scheme-charted étale objects of `Y`.
-/

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open Pseudofunctor.CoGrothendieck
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false

/-- Naturality of `stackFLF_chartRealizationIso` along a morphism of étale scheme charts
`g_et : src'.object ⟶ src.object`. -/
theorem stackFLF_chartRealizationIso_pull {Y : StackInGroupoids.{u}}
    (hY : IsDeligneMumford Y) (M : StackFiniteLocallyFreeModule Y)
    (src' src : SchemeChartEtaleObjectData Y.toSchPseudofunctor)
    (g_et : src'.object ⟶ src.object)
    (T' : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace src'.object.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace src'.object.V).toSchPseudofunctor => A.object))
    (x : ((relativeChartRestriction src.object).obj
      ((SheafOfModules.restrictScalars
        (structureSheafComparison_gen Y.toSchPseudofunctor).hom).obj
        (stackFiniteLocallyFree_toEtale M))).val.obj (op (etaleChartPush src' src g_et T'))) :
    let T_c := etaleChartPush src' src g_et T'
    let θ := etaleChartPushIso src' src g_et T'
    let gArr := etaleChartBaseArrow src' src g_et
    let gBase : src'.U ⟶ src.U := dmEtaleChartMap (W := src) (W' := src') g_et
    let q' : T'.U ⟶ src'.U := schemeChartToBase T' (ofPresheafHom src'.chart.hom.hom)
    let q : T'.U ⟶ src.U := schemeChartToBase T_c (ofPresheafHom src.chart.hom.hom)
    let hq : q' ≫ gBase = q := (schemeChartToBase_etaleChartPush src' src g_et T').symm
    let u' := etaleElemToCoGroth src'.object (etaleChartInitElem src')
    let u := etaleElemToCoGroth src.object (etaleChartInitElem src)
    have hgbase : gArr.base = gBase := (etaleChartBaseArrow_base src' src g_et).trans (Category.id_comp _)
    let τ : (Scheme.Modules.pullback gBase).obj (M.pullback u).obj ⟶ (M.pullback u').obj :=
      (Scheme.Modules.pullbackCongr hgbase.symm).hom.app (M.pullback u).obj ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj gArr.base (M.pullback u)).symm ≫
        (stackFiniteLocallyFree_trans M gArr).hom.hom
    ((stackFLF_chartRealizationIso hY M src').hom.val.app (op T')
        ((stackFiniteLocallyFree_toEtale M).val.map θ.hom.op x)).down =
      ((Scheme.Modules.pullback q').map τ).app ⊤
        (((Scheme.Modules.pullbackComp q' gBase).inv.app (M.pullback u).obj).app ⊤
          (((Scheme.Modules.pullbackCongr hq.symm).hom.app (M.pullback u).obj).app ⊤
            ((stackFLF_chartRealizationIso hY M src).hom.val.app (op T_c) x).down)) := by
  intro T_c θ gArr gBase q' q hq u' u hgbase τ
  let W_c := (relativeChartSiteFunctor src.object).obj T_c
  let W' := (relativeChartSiteFunctor src'.object).obj T'
  obtain ⟨s, hs⟩ := (stackFiniteLocallyFree_toEtaleSection_bijective M (op W_c)).2 x
  have hx : x = (show ((relativeChartRestriction src.object).obj
      ((SheafOfModules.restrictScalars
        (structureSheafComparison_gen Y.toSchPseudofunctor).hom).obj
        (stackFiniteLocallyFree_toEtale M))).val.obj (op T_c) from
      stackFiniteLocallyFree_toEtaleSection M (op W_c) s) := hs.symm
  have hres : (stackFiniteLocallyFree_toEtale M).val.map θ.hom.op x =
      (show ((relativeChartRestriction src'.object).obj
        ((SheafOfModules.restrictScalars
          (structureSheafComparison_gen Y.toSchPseudofunctor).hom).obj
          (stackFiniteLocallyFree_toEtale M))).val.obj (op T') from
        stackFiniteLocallyFree_toEtaleSection M (op W')
          ((stackFiniteLocallyFree_etalePresheaf M.carrier).map θ.hom.op s)) := by
    rw [hx]
    exact (stackFiniteLocallyFree_toEtaleSection_naturality M θ.hom.op s).symm
  rw [hres, hx,
    stackFLF_chartRealizationIso_hom_toEtaleSection,
    stackFLF_chartRealizationIso_hom_toEtaleSection]
  dsimp only
  let γ' := chartTestArrow hY src' T'
  let γ := chartTestArrow hY src T_c
  let δ := etaleSiteHomToCoGroth θ.hom (etaleChartInitElem T') ≫
    eqToHom (etaleChartPushIso_elem_eq src' src g_et T')
  have hδ_comp : δ ≫ γ = γ' ≫ gArr := by
    dsimp only [δ]
    rw [Category.assoc]
    exact etaleSiteHomToCoGroth_pushIso_comp_chartTestArrow hY src' src g_et T'
  have hsec_eq : ((stackFiniteLocallyFree_etalePresheaf M.carrier).map θ.hom.op s).1
        (etaleChartInitElem T') =
      M.carrier.val.presheaf.map δ.op (s.1 (etaleChartInitElem T_c)) := by
    change M.carrier.val.presheaf.map (etaleSiteHomToCoGroth θ.hom (etaleChartInitElem T')).op
        (s.1 ((NatTrans.mapElements θ.hom.φ.hom).obj (etaleChartInitElem T'))) = _
    have hφ : θ.hom.φ = 𝟙 T'.object.V := etaleChartPushIso_hom_φ src' src g_et T'
    have helem : (NatTrans.mapElements θ.hom.φ.hom).obj (etaleChartInitElem T') =
        etaleChartInitElem T_c := by
      change Functor.elementsMk _ _ _ = Functor.elementsMk _ _ _
      rw [hφ]; rfl
    have htr : ∀ {a b : ((relativeChartSiteFunctor src.object).obj T_c).V.obj.Elements}
        (hab : a = b) (f : etaleElemToCoGroth ((relativeChartSiteFunctor src'.object).obj T')
          (etaleChartInitElem T') ⟶ etaleElemToCoGroth ((relativeChartSiteFunctor src.object).obj T_c) a),
        M.carrier.val.presheaf.map f.op (s.1 a) =
          M.carrier.val.presheaf.map (f ≫ eqToHom (congrArg (etaleElemToCoGroth _) hab)).op (s.1 b) := by
      rintro a _ rfl f
      simp only [eqToHom_refl, Category.comp_id]
    exact htr helem (etaleSiteHomToCoGroth θ.hom (etaleChartInitElem T'))
  rw [hsec_eq]
  have hγ' : 𝟙 T'.U ≫ γ'.base = q' := by
    rw [chartTestArrow_base, Category.id_comp, Category.id_comp]
  have hγ : 𝟙 T'.U ≫ γ.base = q := by
    rw [chartTestArrow_base, Category.id_comp, Category.id_comp]
  let isoOver' : Over.mk q' ≅ Over.mk γ'.base := Over.isoMk (Iso.refl T'.U) hγ'
  let isoOver : Over.mk q ≅ Over.mk γ.base := Over.isoMk (Iso.refl T'.U) hγ
  have hpb_comp := stackFiniteLocallyFree_pullbackIso_comp M γ' gArr
    (M.carrier.val.presheaf.map δ.op (s.1 (etaleChartInitElem T_c)))
  rw [← hpb_comp]
  let δOver : Over.mk (γ' ≫ gArr) ⟶ Over.mk γ := Over.homMk δ hδ_comp
  have hnat_u := PresheafOfModules.naturality_apply (M.pullbackIso u).hom δOver.op
    (s.1 (etaleChartInitElem T_c))
  have hδ_res : ((M.pullbackIso u).hom.app (op (Over.mk (γ' ≫ gArr)))).hom
        (M.carrier.val.presheaf.map δ.op (s.1 (etaleChartInitElem T_c))) =
      Scheme.Modules.bigSectionsRestrict (M.pullback u).obj
        ((Over.post (Pseudofunctor.CoGrothendieck.forget Y.toSchPseudofunctor)).map δOver)
        (((M.pullbackIso u).hom.app (op (Over.mk γ))).hom (s.1 (etaleChartInitElem T_c))) := hnat_u
  rw [hδ_res]
  let m0 := ((M.pullbackIso u).hom.app (op (Over.mk γ))).hom (s.1 (etaleChartInitElem T_c))
  let τ₀ : (Scheme.Modules.pullback gArr.base).obj (M.pullback u).obj ⟶ (M.pullback u').obj :=
    eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj gArr.base (M.pullback u)).symm ≫
      (stackFiniteLocallyFree_trans M gArr).hom.hom
  have hbase : (eqToHom (etaleChartPushIso_elem_eq src' src g_et T')).base = 𝟙 T'.U :=
    eqToHom_map (Pseudofunctor.CoGrothendieck.forget Y.toSchPseudofunctor)
      (etaleChartPushIso_elem_eq src' src g_et T')
  have hδ : δ.base = 𝟙 T'.U :=
    (congrArg (fun a : T'.U ⟶ T'.U => 𝟙 T'.U ≫ a) hbase).trans (Category.id_comp _)
  exact bigSectionsRestrict_chart_transition (T := T'.U) (U := src'.U) (V := src.U)
    (a := γ'.base) (b := gArr.base) (c := γ.base) (q' := q') (q := q) (g := gBase)
    (M.pullback u).obj (M.pullback u').obj τ₀ isoOver'.hom
    ((Over.post (Pseudofunctor.CoGrothendieck.forget Y.toSchPseudofunctor)).map δOver)
    isoOver.hom rfl hδ rfl hgbase hq m0

end HodgeAtoms.Stack
