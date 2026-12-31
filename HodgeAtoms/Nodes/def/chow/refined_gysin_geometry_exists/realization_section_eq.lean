module

public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.realization_restrict_section
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.etale_realization_scheme_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.etale_chart_hom_underlying_iso
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».etale_chart_slice.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api

public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Test the value of a map from a bundle on a scheme chart by realizing
both the bundle and the target on the top open subscheme. -/
theorem stackFLF_chartRealizationIso_restriction_eq {Y : StackInGroupoids.{u}}
    (hY : IsDeligneMumford Y) (M : StackFiniteLocallyFreeModule Y)
    (src : SchemeChartEtaleObjectData Y.toSchPseudofunctor)
    (N : src.U.Modules) (hN : N.IsQuasicoherent)
    (B : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))
    (p : (SheafOfModules.restrictScalars
        (structureSheafComparison_gen Y.toSchPseudofunctor).hom).obj
        (stackFiniteLocallyFree_toEtale M) ⟶ B)
    (e : (relativeChartRestriction src.object).obj B ≅
      etaleModuleRealization src.object.V src.U src.chart.hom N hN)
    (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor M.carrier src.object))
    (w : B.val.obj (op src.object)) :
    let j := etaleChartInitElem src
    let u := etaleElemToCoGroth src.object j
    let A := (M.pullback u).obj
    let hA := A.isQuasicoherent_of_isFiniteLocallyFree (M.pullback u).property
    let φ := (stackFLF_chartRealizationIso hY M src).inv ≫
      (relativeChartRestriction src.object).map p ≫ e.hom
    let q := etaleRealizationToSchemeHom src.object.V src.U src.chart A N hA hN φ
    let T := openChartObj src.object.V src.U src.chart ⊤
    let k := schemeChartToBase T (ofPresheafHom src.chart.hom.hom)
    ∀ z : Γ(A, ⊤),
      ((M.pullbackIso u).hom.app (op (Over.mk (𝟙 u)))).hom (s.1 j) =
        Scheme.Hom.pullbackSections (𝟙 src.U) A ⊤ z →
      e.hom.val.app (op T) (B.val.map (sliceChartArrow hY src.object T.object).op w) =
        ULift.up (k.pullbackSections N ⊤ (q.app ⊤ z)) →
      p.val.app (op src.object) (stackFiniteLocallyFree_toEtaleSection M (op src.object) s) = w := by
  intro j u A hA φ q T k z hz hw
  let r := sliceChartArrow hY src.object T.object
  have hr : IsIso r := by
    have : IsIso (EtaleSiteHom.φ r) := by
      have he : EtaleSiteHom.φ r = AlgSpace.ofScheme.map (⊤ : src.U.Opens).ι ≫ src.chart.inv := by
        apply InducedCategory.hom_ext
        ext K x
        rfl
      have : IsIso (⊤ : src.U.Opens).ι :=
        ⟨⟨src.U.topIso.inv, Scheme.ι_toIso_inv src.U, Scheme.toIso_inv_ι src.U⟩⟩
      rw [he]
      infer_instance
    exact etaleSiteHom_isIso_of_underlying_isIso r
  let a := stackFiniteLocallyFree_toEtaleSection M (op src.object) s
  let C := (SheafOfModules.restrictScalars
        (structureSheafComparison_gen Y.toSchPseudofunctor).hom).obj (stackFiniteLocallyFree_toEtale M)
  let b := C.val.map r.op a
  let d := stackFLF_chartRealizationIso hY M src
  have hreal : d.hom.val.app (op T) b = ULift.up (k.pullbackSections A ⊤ z) :=
    stackFLF_chartRealizationIso_hom_restrict hY M src T s z hz
  have hφ := etaleRealizationToSchemeHom_app_spec src.object.V src.U src.chart
    A N hA hN φ T ⊤ le_top z
  dsimp only at hφ
  rw [Scheme.Hom.pullbackSectionsLE_top, Scheme.Hom.pullbackSectionsLE_top] at hφ
  have hq : φ.val.app (op T) (d.hom.val.app (op T) b) =
      e.hom.val.app (op T) (B.val.map r.op w) := by
    rw [hreal,hw]
    exact ULift.ext hφ.symm
  have hinv : d.inv.val.app (op T) (d.hom.val.app (op T) b) = b :=
    congrArg (fun α => α.val.app (op T) b) d.hom_inv_id
  have heq : B.val.map r.op (p.val.app (op src.object) a) = B.val.map r.op w := by
    have hp : e.hom.val.app (op T) (B.val.map r.op (p.val.app (op src.object) a)) =
        e.hom.val.app (op T) (B.val.map r.op w) := by
      change e.hom.val.app (op T) (p.val.app (op _) (d.inv.val.app (op T)
        (d.hom.val.app (op T) b))) = _ at hq
      rw [hinv] at hq
      exact (congrArg (fun t => e.hom.val.app (op T) t)
        (PresheafOfModules.naturality_apply p.val r.op a).symm).trans hq
    have hl : ∀ x : B.val.obj (op ((relativeChartSiteFunctor src.object).obj T)), e.inv.val.app (op T) (e.hom.val.app (op T) x) = x :=
      fun x => congrArg (fun α => α.val.app (op T) x) e.hom_inv_id
    exact (hl _).symm.trans ((congrArg (e.inv.val.app (op T)) hp).trans (hl _))
  exact (ConcreteCategory.bijective_of_isIso (B.val.presheaf.map r.op)).1 heq

end HodgeAtoms.Stack
