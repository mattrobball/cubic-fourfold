module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.opens_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.chart_slice_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.geometric_chart_comparison_is_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.slice_section_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.slice_module_indexed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.ring_values

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces TauCeti.SheafOfModules

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

set_option quotPrecheck false in
local notation "SchemeCharts(" X ")" =>
  InducedCategory (AlgebraicSpaceEtaleObject X) (fun A : SchemeChartEtaleObjectData X => A.object)

variable {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
  {D : Type 1} [SmallCategory D] {K : GrothendieckTopology D} {T : Sheaf K CommRingCat.{1}}
  (v : Sheaf.RingedToposMorphism (structureSheafCommRing X.toSchPseudofunctor) T)
  (q : SchemeCharts(X.toSchPseudofunctor) ⥤ D)
  (d : v.geometric.R ⋙ sheafToPresheaf (etaleTopology X.toSchPseudofunctor) (Type 1) ⋙
      (Functor.whiskeringLeft _ _ _).obj (inducedFunctor _ :
        SchemeCharts(X.toSchPseudofunctor) ⥤ AlgebraicSpaceEtaleObject X.toSchPseudofunctor).op ≅
    sheafToPresheaf K (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op)
  {W : Scheme.{0}} (w : StackInGroupoids.Hom (schemeStack W) X)
  (hw : IsRepresentableWith (HoldsViaSome @Etale) w)

/-- **Sections of a slice direct image over the opens of a scheme chart.** For a morphism on slices
at a scheme chart `W`, the module on `W` given by the direct image of a module `N` has, over an open
`U` of `W`, the sections of `N` over the image of the chart `U`. -/
theorem exists_chartSlice_opensSections
    (dat : ChartSliceData (structureSheafCommRing X.toSchPseudofunctor) T v
      (schemeChartObject w hw) (q.obj (schemeChart w hw))
      (geometricChartComparison (inducedFunctor _) q v.geometric d (schemeChart w hw))) :
    ∃ f : ∀ (N : SheafOfModules.{1} (ringCatSheaf (T.over (q.obj (schemeChart w hw)))))
        (U : W.Opens),
        ((normalChartSliceModules hX (schemeChartObject w hw)).obj
          ((Sheaf.moduleDirectImage dat.vA).obj N)).val.obj (op ((opensEtaleObjects W).obj U)) ≃+
        N.val.obj (op (Over.mk (q.map (opensChartsArrow hX w hw U)))),
      (∀ {N N' : SheafOfModules.{1} (ringCatSheaf (T.over (q.obj (schemeChart w hw))))}
        (ψ : N ⟶ N') (U : W.Opens)
        (x : ((normalChartSliceModules hX (schemeChartObject w hw)).obj
          ((Sheaf.moduleDirectImage dat.vA).obj N)).val.obj (op ((opensEtaleObjects W).obj U))),
        f N' U (((normalChartSliceModules hX (schemeChartObject w hw)).map
          ((Sheaf.moduleDirectImage dat.vA).map ψ)).val.app (op ((opensEtaleObjects W).obj U)) x) =
          ψ.val.app _ (f N U x)) ∧
      (∀ (N : SheafOfModules.{1} (ringCatSheaf (T.over (q.obj (schemeChart w hw)))))
        {U V : W.Opens} (i : U ⟶ V)
        (kq : Over.mk (q.map (opensChartsArrow hX w hw U)) ⟶
          Over.mk (q.map (opensChartsArrow hX w hw V)))
        (_ : kq.left = q.map ((opensCharts hX w hw).map i))
        (x : ((normalChartSliceModules hX (schemeChartObject w hw)).obj
          ((Sheaf.moduleDirectImage dat.vA).obj N)).val.obj (op ((opensEtaleObjects W).obj V))),
        f N U (((normalChartSliceModules hX (schemeChartObject w hw)).obj
          ((Sheaf.moduleDirectImage dat.vA).obj N)).val.map ((opensEtaleObjects W).map i).op x) =
          N.val.map kq.op (f N V x)) ∧
      ∀ (N : SheafOfModules.{1} (ringCatSheaf (T.over (q.obj (schemeChart w hw)))))
        (U : W.Opens) (g : globalFunctions ((opensEtaleObjects W).obj U).V.obj)
        (x : ((normalChartSliceModules hX (schemeChartObject w hw)).obj
          ((Sheaf.moduleDirectImage dat.vA).obj N)).val.obj (op ((opensEtaleObjects W).obj U))),
        f N U ((show (ringCatSheaf (structureSheafCommRing
            (ofAlgSpace (schemeChartObject w hw).V).toSchPseudofunctor)).obj.obj (op ((opensEtaleObjects W).obj U)) from
              (toSheafify (etaleTopology (ofAlgSpace (schemeChartObject w hw).V).toSchPseudofunctor)
                (structurePresheaf (ofAlgSpace (schemeChartObject w hw).V).toSchPseudofunctor)).app
                  (op ((opensEtaleObjects W).obj U)) g) • x) =
          (show (ringCatSheaf (T.over (q.obj (schemeChart w hw)))).obj.obj
              (op (Over.mk (q.map (opensChartsArrow hX w hw U)))) from
            (d.hom.app ((sheafCompose K (forget CommRingCat)).obj T)).app
              (op ((opensCharts hX w hw).obj U))
              ((((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction v.geometric).homEquiv
                _ T v.structureMap).hom.app (op ((opensCharts hX w hw).obj U).object)).hom
                ((toSheafify (etaleTopology X.toSchPseudofunctor)
                  (structurePresheaf X.toSchPseudofunctor)).app
                    (op ((opensCharts hX w hw).obj U).object) g))) • f N U x := by
  obtain ⟨σ, hσ, hσr⟩ := exists_sliceSectionIso (inducedFunctor _) q d (schemeChart w hw) dat
  let b : ∀ {U V : W.Opens}, (U ⟶ V) → (Over.mk (q.map (opensChartsArrow hX w hw U)) ⟶
      Over.mk (q.map (opensChartsArrow hX w hw V))) := fun i =>
    Over.homMk (q.map ((opensCharts hX w hw).map i))
      ((q.map_comp _ _).symm.trans (congrArg q.map (opensCharts_map_arrow hX w hw i)))
  obtain ⟨f, hn, hr, hs⟩ := exists_sliceModules_indexedSections hX (schemeChartObject w hw)
    dat.vA (opensEtaleObjects W)
    (fun U => Over.mk (q.map (opensChartsArrow hX w hw U))) b
    (fun U => σ (opensChartsArrow hX w hw U))
    (fun {U V} i N x => hσ ((opensCharts hX w hw).map i) (opensChartsArrow hX w hw V)
      (opensChartsArrow hX w hw U) (opensCharts_map_arrow hX w hw i)
      ((sliceChartFunctor hX (schemeChartObject w hw)).map ((opensEtaleObjects W).map i)) rfl
      (b i) rfl N x)
  refine ⟨f, fun ψ U x => hn ψ U x, ?_, ?_⟩
  · intro N U V i kq hkq x
    obtain rfl : kq = b i := Over.OverMorphism.ext hkq
    exact hr N i x
  · intro N U g x
    refine hs N U _ _ ?_ x
    refine Eq.trans ?_ (hσr (opensChartsArrow hX w hw U) _)
    exact congrArg (fun t => (σ (opensChartsArrow hX w hw U)).hom.app _
      ((((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction dat.vA.geometric).homEquiv _ _
        dat.vA.structureMap).hom.app _).hom t))
      (normalChartSliceStructureIso_inv_toSheafify hX (schemeChartObject w hw)
        ((opensEtaleObjects W).obj U) g)

end HodgeAtoms.Stack
