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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.chart_slice_lift_over_map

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
  {Y : D} (γ : q.obj (schemeChart w hw) ⟶ Y)
  (G : 𝒟 ⥤ SheafOfModules.{1} (ringCatSheaf (T.over Y)))

/-- **The same from a family of sections over all small charts.** It is enough to know the sections
of the modules on the slice over every object that is identified with an open subscheme, and to
identify the images of the charts of the opens with those opens. -/
theorem nonempty_zariskiLift_iso_chartSlice_family
    (dat : ChartSliceData (structureSheafCommRing X.toSchPseudofunctor) T v
      (schemeChartObject w hw) (q.obj (schemeChart w hw))
      (geometricChartComparison (inducedFunctor _) q v.geometric d (schemeChart w hw)))
    (pY : Over Y ⥤ Over W)
    (P : ∀ {U : W.Opens} {B : Over Y} (_ : Over.mk U.ι ≅ pY.obj B),
      (ringCatSheaf (T.over Y)).obj.obj (op B) → Γ(W, U) → Prop)
    (e : ∀ {U : W.Opens} {B : Over Y} (_ : Over.mk U.ι ≅ pY.obj B) (M : 𝒟),
      Γ(m.obj M, U) ≃+ (G.obj M).val.obj (op B))
    (henat : ∀ {U : W.Opens} {B : Over Y} (ε : Over.mk U.ι ≅ pY.obj B) {M N : 𝒟}
      (φ : M ⟶ N) (s : Γ(m.obj M, U)),
      (G.map φ).val.app (op B) (e ε M s) = e ε N ((m.map φ).app U s))
    (heres : ∀ {U U' : W.Opens} {B B' : Over Y} (ε : Over.mk U.ι ≅ pY.obj B)
      (ε' : Over.mk U'.ι ≅ pY.obj B') (h : U' ≤ U) (k : B' ⟶ B)
      (_ : (Over.homMk (W.homOfLE h) (by simp) : Over.mk U'.ι ⟶ Over.mk U.ι) ≫ ε.hom =
        ε'.hom ≫ pY.map k) (M : 𝒟) (s : Γ(m.obj M, U)),
      (G.obj M).val.map k.op (e ε M s) = e ε' M ((m.obj M).presheaf.map (homOfLE h).op s))
    (hesmul : ∀ {U : W.Opens} {B : Over Y} (ε : Over.mk U.ι ≅ pY.obj B) (M : 𝒟)
      (a : (ringCatSheaf (T.over Y)).obj.obj (op B)) (r : Γ(W, U)) (s : Γ(m.obj M, U)),
      P ε a r → e ε M (r • s) = a • e ε M s)
    (ε : ∀ U : W.Opens, Over.mk U.ι ≅
      pY.obj ((Over.map γ).obj (Over.mk (q.map (opensChartsArrow hX w hw U)))))
    (hεres : ∀ {U V : W.Opens} (i : U ⟶ V)
      (kq : Over.mk (q.map (opensChartsArrow hX w hw U)) ⟶
        Over.mk (q.map (opensChartsArrow hX w hw V)))
      (_ : kq.left = q.map ((opensCharts hX w hw).map i)),
      (Over.homMk (W.homOfLE i.le) (by simp) : Over.mk U.ι ⟶ Over.mk V.ι) ≫ (ε V).hom =
        (ε U).hom ≫ pY.map ((Over.map γ).map kq))
    (hring : ∀ (U : W.Opens) (r : Γ(W, U)), P (ε U)
      (show (ringCatSheaf (T.over Y)).obj.obj
          (op ((Over.map γ).obj (Over.mk (q.map (opensChartsArrow hX w hw U))))) from
        (d.hom.app ((sheafCompose K (forget CommRingCat)).obj T)).app
            (op ((opensCharts hX w hw).obj U))
            ((((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction v.geometric).homEquiv
              _ T v.structureMap).hom.app (op ((opensCharts hX w hw).obj U).object)).hom
              ((toSheafify (etaleTopology X.toSchPseudofunctor)
                (structurePresheaf X.toSchPseudofunctor)).app
                  (op ((opensCharts hX w hw).obj U).object)
                  ((representedGlobalSectionsEvaluation U.toScheme).symm
                    (W.restrictFunctorΓ.inv.app (op U) r))))) r) :
    Nonempty (m ⋙ nativeZariskiModuleLift W ≅
      ((G ⋙ SheafOfModules.overMap (ringCatSheaf T) γ) ⋙ Sheaf.moduleDirectImage dat.vA ⋙
        normalChartSliceModules hX (schemeChartObject w hw)) ⋙
        Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism W)) :=
  nonempty_zariskiLift_iso_chartSlice_overMap hX v q d w hw m γ G dat (fun M U => e (ε U) M)
    (fun φ U s => henat (ε U) φ s)
    (fun M _ _ i kq hkq s => heres (ε _) (ε _) i.le ((Over.map γ).map kq) (hεres i kq hkq) M s)
    (fun M U r s => hesmul (ε U) M _ r s (hring U r))

end HodgeAtoms.Stack
