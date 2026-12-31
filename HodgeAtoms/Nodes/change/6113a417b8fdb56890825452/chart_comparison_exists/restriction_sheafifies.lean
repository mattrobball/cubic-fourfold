module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_comparison_exists.restricted_differential_presheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_comparison_exists.cocontinuous
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open PresheafOfModulesOfCommRing PresheafOfModulesOfCommRing.DifferentialsConstruction

universe u

namespace HodgeAtoms.Stack

/-- The chart restriction of a relative differential sheaf is the sheafification, on the
scheme-object site of the chart, of the chart differential presheaf, compatibly with the
universal derivations. -/
@[blueprint "stack_relative_differential_chart_restriction_sheafifies"]
theorem relativeChartRestriction_sheafifies {X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X)
    {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {S : Sheaf (etaleTopology X.toSchPseudofunctor) CommRingCat.{u + 1}}
    (α : S ⟶ structureSheafCommRing X.toSchPseudofunctor) :
    ∃ e : (relativeChartRestriction V).obj (sheafDifferentialPair α).1 ≅
        (PresheafOfModules.sheafification
          (R := ⟨_, chartRealizationStructureRingPresheaf_isSheaf V.V⟩)
          (𝟙 (chartRealizationStructureRingPresheaf (ofAlgSpace V.V).toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat))).obj
          (relativeChartDifferentialPresheaf V α),
      ∀ (T : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace V.V).toSchPseudofunctor)
          (fun A : SchemeChartEtaleObjectData (ofAlgSpace V.V).toSchPseudofunctor => A.object))
        (x : (structureSheafCommRing X.toSchPseudofunctor).obj.obj
          (op ((relativeChartSiteFunctor V).obj T))),
        (e.hom.val.app (op T))
          ((sheafDifferentialPair α).2.d (X := op ((relativeChartSiteFunctor V).obj T)) x) =
          ((PresheafOfModules.sheafificationAdjunction
              (R := ⟨_, chartRealizationStructureRingPresheaf_isSheaf V.V⟩)
              (𝟙 (chartRealizationStructureRingPresheaf (ofAlgSpace V.V).toSchPseudofunctor ⋙
                forget₂ CommRingCat RingCat))).unit.app
            (relativeChartDifferentialPresheaf V α)).app (op T)
            ((derivation' α.hom).d (X := op ((relativeChartSiteFunctor V).obj T)) x) := by
  haveI : (relativeChartSiteFunctor V).IsContinuous
      (schemeObjectSite (ofAlgSpace V.V).toSchPseudofunctor)
      (etaleTopology X.toSchPseudofunctor) :=
    relativeChartSiteFunctor_continuous V
  haveI : (relativeChartSiteFunctor V).IsCocontinuous
      (schemeObjectSite (ofAlgSpace V.V).toSchPseudofunctor)
      (etaleTopology X.toSchPseudofunctor) :=
    relativeChartSiteFunctor_isCocontinuous hX V
  let F := relativeChartSiteFunctor V
  let RK := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)
  let Rchart : Sheaf (schemeObjectSite (ofAlgSpace V.V).toSchPseudofunctor) RingCat.{u + 1} :=
    ⟨_, chartRealizationStructureRingPresheaf_isSheaf V.V⟩
  let η := toSheafify (etaleTopology X.toSchPseudofunctor) (structurePresheaf X.toSchPseudofunctor)
  let φpre : Rchart.obj ⟶ F.op ⋙ RK.obj :=
    ⟨fun U => (forget₂ CommRingCat RingCat).map (η.app (F.op.obj U)),
      fun U W g => (CategoryTheory.Functor.whiskerRight η
        (forget₂ CommRingCat RingCat)).naturality (F.op.map g)⟩
  let P := relativeDifferentials' α.hom
  let Q : PresheafOfModules Rchart.obj := (PresheafOfModules.pushforward (F := F) φpre).obj P
  let LHS : SheafOfModules Rchart := (relativeChartRestriction V).obj (sheafDifferentialPair α).1
  let tmap : Q ⟶ LHS.val :=
    (PresheafOfModules.pushforward (F := F) φpre).map
      ((PresheafOfModules.sheafificationAdjunction (𝟙 RK.obj)).unit.app P)
  have hW : (schemeObjectSite (ofAlgSpace V.V).toSchPseudofunctor).W
      ((PresheafOfModules.toPresheaf Rchart.obj).map tmap) := by
    have h1 : (PresheafOfModules.toPresheaf Rchart.obj).map tmap =
        Functor.whiskerLeft F.op (toSheafify (etaleTopology X.toSchPseudofunctor) P.presheaf) := by
      rfl
    rw [h1]
    exact (GrothendieckTopology.W_iff_isLocallyBijective _ _).mpr
      ⟨Presheaf.isLocallyInjective_whisker
          (schemeObjectSite (ofAlgSpace V.V).toSchPseudofunctor)
          (etaleTopology X.toSchPseudofunctor) F _,
        Presheaf.isLocallySurjective_whisker
          (schemeObjectSite (ofAlgSpace V.V).toSchPseudofunctor)
          (etaleTopology X.toSchPseudofunctor) F _⟩
  haveI : IsIso ((PresheafOfModules.sheafification (𝟙 Rchart.obj)).map tmap) := by
    change ((MorphismProperty.isomorphisms _).inverseImage
      (PresheafOfModules.sheafification (𝟙 Rchart.obj))) tmap
    rw [← PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms]
    exact hW
  let e : LHS ≅ (PresheafOfModules.sheafification (𝟙 Rchart.obj)).obj Q :=
    ((asIso ((PresheafOfModules.sheafification (𝟙 Rchart.obj)).map tmap)) ≪≫
      TauCeti.SheafOfModules.sheafificationIso Rchart LHS).symm
  refine ⟨e, ?_⟩
  intro T x
  have htri : (PresheafOfModules.sheafificationAdjunction (𝟙 Rchart.obj)).unit.app LHS.val ≫
        (TauCeti.SheafOfModules.sheafificationIso Rchart LHS).hom.val =
      𝟙 LHS.val := by
    rw [TauCeti.SheafOfModules.sheafificationIso_hom]
    exact CategoryTheory.Adjunction.right_triangle_components
      (PresheafOfModules.sheafificationAdjunction (𝟙 Rchart.obj)) LHS
  have hkey : (PresheafOfModules.sheafificationAdjunction (𝟙 Rchart.obj)).unit.app Q ≫
        e.inv.val =
      tmap := by
    have hnat := (PresheafOfModules.sheafificationAdjunction (𝟙 Rchart.obj)).unit.naturality tmap
    calc (PresheafOfModules.sheafificationAdjunction (𝟙 Rchart.obj)).unit.app Q ≫ e.inv.val
        = ((PresheafOfModules.sheafificationAdjunction (𝟙 Rchart.obj)).unit.app Q ≫
            ((PresheafOfModules.sheafification (𝟙 Rchart.obj)).map tmap).val) ≫
            (TauCeti.SheafOfModules.sheafificationIso Rchart LHS).hom.val := rfl
      _ = (tmap ≫ (PresheafOfModules.sheafificationAdjunction (𝟙 Rchart.obj)).unit.app
            LHS.val) ≫ (TauCeti.SheafOfModules.sheafificationIso Rchart LHS).hom.val :=
          congrArg (· ≫ _) hnat.symm
      _ = tmap ≫ ((PresheafOfModules.sheafificationAdjunction (𝟙 Rchart.obj)).unit.app
            LHS.val ≫ (TauCeti.SheafOfModules.sheafificationIso Rchart LHS).hom.val) :=
          Category.assoc _ _ _
      _ = tmap := by rw [htri, Category.comp_id]
  have h2 : e.inv.val.app (op T)
        (((PresheafOfModules.sheafificationAdjunction (𝟙 Rchart.obj)).unit.app Q).app (op T)
          ((derivation' α.hom).d (X := op ((relativeChartSiteFunctor V).obj T)) x)) =
      (sheafDifferentialPair α).2.d x :=
    congrArg (fun m => m.app (op T)
      ((derivation' α.hom).d (X := op ((relativeChartSiteFunctor V).obj T)) x)) hkey
  have hinv : e.inv.val ≫ e.hom.val =
      𝟙 ((PresheafOfModules.sheafification (𝟙 Rchart.obj)).obj Q).val :=
    congrArg (fun f => f.val) (Iso.inv_hom_id e)
  have hcalc : e.hom.val.app (op T) ((sheafDifferentialPair α).2.d x) =
      (((PresheafOfModules.sheafificationAdjunction (𝟙 Rchart.obj)).unit.app Q).app (op T)
        ((derivation' α.hom).d (X := op ((relativeChartSiteFunctor V).obj T)) x)) :=
    (congrArg (e.hom.val.app (op T)) h2).symm.trans (by
      change ((e.inv.val ≫ e.hom.val).app (op T))
          (((PresheafOfModules.sheafificationAdjunction (𝟙 Rchart.obj)).unit.app Q).app (op T)
            ((derivation' α.hom).d (X := op ((relativeChartSiteFunctor V).obj T)) x)) = _
      rw [hinv]
      rfl)
  exact hcalc

end HodgeAtoms.Stack
