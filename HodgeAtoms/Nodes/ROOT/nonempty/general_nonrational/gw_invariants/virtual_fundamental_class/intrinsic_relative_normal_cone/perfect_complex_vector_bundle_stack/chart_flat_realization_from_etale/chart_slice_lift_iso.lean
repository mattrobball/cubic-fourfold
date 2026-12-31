module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.opens_charts
public import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.chart_slice_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.geometric_chart_comparison_is_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism.module_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.chart_slice_functor_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.lift_comparison

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces TauCeti.SheafOfModules

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.SheafOfModules
open HodgeAtoms.SchemeEtaleZariski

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
  {𝒟 : Type*} [Category 𝒟] (m : 𝒟 ⥤ W.Modules)
  (G : 𝒟 ⥤ SheafOfModules.{1} (ringCatSheaf (T.over (q.obj (schemeChart w hw)))))

/-- **A module on a chart from its sections on the slice, as a direct image.** If the sections of
modules on a scheme chart `W` over opens are the sections of modules on the slice over the images of
the charts of those opens, then the Zariski lift of the modules on `W` is the direct image of the
modules on the étale site of `W` that the slice gives. -/
theorem nonempty_zariskiLift_iso_chartSlice
    (dat : ChartSliceData (structureSheafCommRing X.toSchPseudofunctor) T v
      (schemeChartObject w hw) (q.obj (schemeChart w hw))
      (geometricChartComparison (inducedFunctor _) q v.geometric d (schemeChart w hw)))
    (e : ∀ (M : 𝒟) (U : W.Opens), Γ(m.obj M, U) ≃+ (G.obj M).val.obj
      (op (Over.mk (q.map (opensChartsArrow hX w hw U)))))
    (henat : ∀ {M M' : 𝒟} (φ : M ⟶ M') (U : W.Opens) (s : Γ(m.obj M, U)),
      (G.map φ).val.app _ (e M U s) = e M' U ((m.map φ).app U s))
    (heres : ∀ (M : 𝒟) {U V : W.Opens} (i : U ⟶ V)
      (kq : Over.mk (q.map (opensChartsArrow hX w hw U)) ⟶
        Over.mk (q.map (opensChartsArrow hX w hw V)))
      (_ : kq.left = q.map ((opensCharts hX w hw).map i)) (s : Γ(m.obj M, V)),
      (G.obj M).val.map kq.op (e M V s) = e M U ((m.obj M).presheaf.map i.op s))
    (hesmul : ∀ (M : 𝒟) (U : W.Opens) (r : Γ(W, U)) (s : Γ(m.obj M, U)),
      e M U (r • s) =
        (show (ringCatSheaf (T.over (q.obj (schemeChart w hw)))).obj.obj
            (op (Over.mk (q.map (opensChartsArrow hX w hw U)))) from
          (d.hom.app ((sheafCompose K (forget CommRingCat)).obj T)).app
            (op ((opensCharts hX w hw).obj U))
            ((((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction v.geometric).homEquiv
              _ T v.structureMap).hom.app (op ((opensCharts hX w hw).obj U).object)).hom
              ((toSheafify (etaleTopology X.toSchPseudofunctor)
                (structurePresheaf X.toSchPseudofunctor)).app
                  (op ((opensCharts hX w hw).obj U).object)
                  ((representedGlobalSectionsEvaluation U.toScheme).symm
                    (W.restrictFunctorΓ.inv.app (op U) r))))) • e M U s) :
    Nonempty (m ⋙ nativeZariskiModuleLift W ≅
      (G ⋙ Sheaf.moduleDirectImage dat.vA ⋙ normalChartSliceModules hX (schemeChartObject w hw)) ⋙
        Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism W)) := by
  obtain ⟨k, hknat, hkres, hksmul⟩ :=
    exists_chartSlice_functorSections hX v q d w hw m G dat e henat heres hesmul
  exact nonempty_nativeZariskiModuleLift_iso_directImage m _ k hknat hkres hksmul

end HodgeAtoms.Stack
