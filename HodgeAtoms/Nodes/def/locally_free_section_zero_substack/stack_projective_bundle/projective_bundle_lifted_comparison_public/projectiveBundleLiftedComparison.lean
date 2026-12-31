module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.native_zariski_module_lift_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_module
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_etale_pullback.api
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_point_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.scheme_curve_index_comparison_public.curveIndexDirectImageCommShift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Bicategory
open HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
  (F : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))

/-- Comparison of the ordinary small étale pullbacks along an arrow between test objects. -/
def projectiveBundleEtaleBaseChange {x' x : Y.toSchPseudofunctor.CoGrothendieck} (a : x' ⟶ x) :
    projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x') ≅
      (Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism (schemeStackMap a.base)
        (schemeStack_isDeligneMumford x.base) (schemeStack_isDeligneMumford x'.base))).obj
          (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x)) := by
  let d := projectiveBundlePointIso a
  let hx := schemeStack_isDeligneMumford x.base
  let hx' := schemeStack_isDeligneMumford x'.base
  let e := etaleRingedToposTwoCellIso hY hx' d
  let c := etaleRingedToposCompositionIso (projectiveBundlePoint x) (schemeStackMap a.base) hY hx hx'
  exact projectiveBundleTestEtalePullbackIso hY F (projectiveBundlePoint x') ≪≫
    (Sheaf.modulePullbackTwoIso.{u + 1} (e.trans c) ≪≫
      Sheaf.modulePullbackCompIso.{u + 1} (inducedEtaleRingedToposMorphism (projectiveBundlePoint x) hY hx)
        (inducedEtaleRingedToposMorphism (schemeStackMap a.base) hx hx')).app
      ((SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj F) ≪≫
    (Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism (schemeStackMap a.base) hx hx')).mapIso
      (projectiveBundleTestEtalePullbackIso hY F (projectiveBundlePoint x)).symm

/-- The mate of the ringed étale–Zariski square, on ordinary modules, for an
explicit invertible ring-compatible 2-cell `sq` between the two composites. -/
def projectiveBundleZariskiBaseChange {T' T : Scheme.{u}} (g : T' ⟶ T)
    (sq : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp
        (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
        (etaleZariskiRingedToposMorphism T'))
      (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism T)
        (inducedEtaleRingedToposMorphism (schemeStackMap g)
          (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford T')))) :
    let fZ := zariskiLiftedRingedToposMorphism.{u, u + 1} g
    let fE := inducedEtaleRingedToposMorphism (schemeStackMap g)
      (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford T')
    Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism T) ⋙ Sheaf.modulePullback.{u + 1} _ _ fZ ⟶
      Sheaf.modulePullback.{u + 1} _ _ fE ⋙ Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism T') := by
  intro fZ fE
  exact mateEquiv
    (Sheaf.modulePullbackDirectImageAdjunction _ _ (etaleZariskiRingedToposMorphism T))
    (Sheaf.modulePullbackDirectImageAdjunction _ _ (etaleZariskiRingedToposMorphism T'))
    (HodgeAtoms.SchemeEtaleZariski.schemeCurveIndexPullbackSquare g sq).hom


variable {r : ℕ} (hF : EtaleModuleHasRank F r)

/-- Comparison on the lifted Zariski site, transported from the small étale pullback. -/
def liftedZariskiComparison {T' T : Scheme.{u}} (g : T' ⟶ T)
    (M : T.Modules) (M' : T'.Modules)
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {E' : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing (schemeStack T').toSchPseudofunctor))}
    (η : (nativeZariskiModuleLift T).obj M ≅
      (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism T)).obj E)
    (η' : (nativeZariskiModuleLift T').obj M' ≅
      (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism T')).obj E')
    (d : E' ≅ (Sheaf.modulePullback.{u + 1} _ _ (inducedEtaleRingedToposMorphism (schemeStackMap g)
      (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford T'))).obj E)
    (sq : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp
        (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
        (etaleZariskiRingedToposMorphism T'))
      (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism T)
        (inducedEtaleRingedToposMorphism (schemeStackMap g)
          (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford T')))) :
    (nativeZariskiModuleLift T').obj ((Scheme.Modules.pullback g).obj M) ⟶
      (nativeZariskiModuleLift T').obj M' := by
  let fZ := zariskiLiftedRingedToposMorphism.{u, u + 1} g
  exact (asIso (nativeZariskiLift_pullback g)).inv.app M ≫
    (Sheaf.modulePullback.{u + 1} _ _ fZ).map η.hom ≫
    (projectiveBundleZariskiBaseChange g sq).app E ≫
    (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism T')).map d.inv ≫ η'.inv

/-- The lifted scheme-module comparison induced by a morphism `a : x' ⟶ x` of test objects.
The scheme component is `a.base`; the fibre component is a fibre arrow. Under the étale rank
witness `hF`, this applies `liftedZariskiComparison` to the test modules and their lift
isomorphisms at `projectiveBundlePoint x` and `projectiveBundlePoint x'`, together with
`projectiveBundleEtaleBaseChange hY F a`. The value is the coefficient lift on native Zariski
module lifts, not the scheme-module isomorphism asserted by the native comparison theorem. -/
def projectiveBundleLiftedComparison {x' x : Y.toSchPseudofunctor.CoGrothendieck} (a : x' ⟶ x)
    (sq : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp
        (zariskiLiftedRingedToposMorphism.{u, u + 1} a.base)
        (etaleZariskiRingedToposMorphism x'.base))
      (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism x.base)
        (inducedEtaleRingedToposMorphism (schemeStackMap a.base)
          (schemeStack_isDeligneMumford x.base) (schemeStack_isDeligneMumford x'.base)))) :=
  liftedZariskiComparison a.base
    (projectiveBundleTestModule hY F hF (projectiveBundlePoint x)).obj
    (projectiveBundleTestModule hY F hF (projectiveBundlePoint x')).obj
    (projectiveBundleTestModule_liftIso hY F hF (projectiveBundlePoint x))
    (projectiveBundleTestModule_liftIso hY F hF (projectiveBundlePoint x'))
    (projectiveBundleEtaleBaseChange hY F a) sq


end HodgeAtoms.Stack
