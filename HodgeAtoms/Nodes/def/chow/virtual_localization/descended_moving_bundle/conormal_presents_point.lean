module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.scheme_point_object
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.squareCellComponent
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePullbackComparison
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».etale_chart_slice
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_laws.api

public section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u
attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false

/-- The section pair induces an arrow between the representing points over the relative
chart map. A pulled family evaluates there by restriction along the induced arrow. -/
theorem etalePullbackSection_point {P F : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom P F) (hP : IsDeligneMumford P) (hF : IsDeligneMumford F)
    (W : SchemeChartEtaleObjectData P.toSchPseudofunctor)
    (V : SchemeChartEtaleObjectData F.toSchPseudofunctor)
    (α : ((sectionPairFunctor p hF hP).obj V.object).obj.obj (op W.object)) :
    let j := Functor.elementsMk W.object.V.obj (op W.U) (W.chart.inv.hom.app (op W.U) (𝟙 W.U))
    let k := Functor.elementsMk V.object.V.obj (op V.U) (V.chart.inv.hom.app (op V.U) (𝟙 V.U))
    let y : (ofAlgSpace W.object.V).toSchPseudofunctor.CoGrothendieck := schemePointObject (T := W.U) (ofPresheafHom W.chart.inv.hom)
    let z : (ofAlgSpace V.object.V).toSchPseudofunctor.CoGrothendieck := schemePointObject (T := V.U) (ofPresheafHom V.chart.inv.hom)
    let φ : StackInGroupoids.Hom (ofAlgSpace W.object.V) (ofAlgSpace V.object.V) := ofPresheafHom α.1.hom
    ∃ e : (CoGrothendieck.map φ).obj y ⟶ z,
      e.base = relativeChartMap p hP hF W V α ∧
      ∀ (D : StackFiniteLocallyFreeModule F)
        (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor D.carrier V.object)),
        (stackFiniteLocallyFree_etalePullbackSection p hF hP D V.object s W.object α).1 j =
          D.carrier.val.presheaf.map
            (squareCellComponent W.object.v p φ V.object.v α.2.symm y ≫
              (CoGrothendieck.map V.object.v).map e).op (s.1 k) := by
  intro j k y z φ
  let l := (NatTrans.mapElements α.1.hom).obj j
  let a : W.U ⟶ V.U := V.chart.hom.hom.app (op W.U) l.2
  have ha : a = relativeChartMap p hP hF W V α := by
    have hh := congrArg (fun m => m.app (op W.U) (𝟙 W.U)) (relativeChartMap_yonedaMap p hP hF W V α)
    exact hh.symm.trans (Category.id_comp (relativeChartMap p hP hF W V α))
  let r : k ⟶ l := ⟨a.op, by
    have hn := congrArg (fun m => m (𝟙 V.U)) (V.chart.inv.hom.naturality a.op)
    have hid : V.chart.inv.hom.app l.1 (V.chart.hom.hom.app l.1 l.2) = l.2 :=
      congrArg (fun η => η.hom.app l.1 l.2) V.chart.hom_inv_id
    exact hn.symm.trans ((congrArg (V.chart.inv.hom.app l.1) (Category.comp_id a)).trans hid)⟩
  let e : (CoGrothendieck.map φ).obj y ⟶ z := ⟨a, homOfEq V.object.V.obj r.2.symm⟩
  refine ⟨e, ha, ?_⟩
  intro D s
  let δ := squareCellComponent W.object.v p φ V.object.v α.2.symm y
  have hδ : δ = (CoGrothendieck.ι F.toSchPseudofunctor y.base).map
      ((α.2.inv.as.app ⟨op y.base⟩).toNatTrans.app y.fiber) :=
    (Category.id_comp _).trans ((Category.comp_id _).trans (totalModificationComponent_hom α.2.symm y))
  have hs : D.carrier.val.presheaf.map ((CoGrothendieck.map V.object.v).map e).op (s.1 k) = s.1 l :=
    s.2 r
  rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, hs]
  rw [stackFiniteLocallyFree_etalePullbackSection_apply]
  unfold δ at hδ
  rw [hδ]
  rfl

end HodgeAtoms
