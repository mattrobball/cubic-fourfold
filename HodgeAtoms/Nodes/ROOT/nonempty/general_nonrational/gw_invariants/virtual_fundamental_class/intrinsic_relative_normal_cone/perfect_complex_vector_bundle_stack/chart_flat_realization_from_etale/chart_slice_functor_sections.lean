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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.chart_slice_sections

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces TauCeti.SheafOfModules

namespace HodgeAtoms.Stack

/-- Suppose sections of the modules `N(M)` over objects `B U` compute, additively, both the sections
`G M U` and the sections `E M U`. Then `G` and `E` have the same sections, and any three pairs of
operations that correspond on both sides correspond to each other. -/
theorem exists_sections_of_common {I Ob : Type*} {G H E : Ob → I → Type*}
    [∀ M U, Add (G M U)] [∀ M U, Add (H M U)] [∀ M U, Add (E M U)]
    (e : ∀ M U, G M U ≃+ H M U) (f : ∀ M U, E M U ≃+ H M U) :
    ∃ k : ∀ M U, G M U ≃+ E M U,
      ∀ {M M' : Ob} {U U' : I} (a : G M U → G M' U') (b : H M U → H M' U') (c : E M U → E M' U'),
        (∀ s, e M' U' (a s) = b (e M U s)) → (∀ x, f M' U' (c x) = b (f M U x)) →
          ∀ s, k M' U' (a s) = c (k M U s) := by
  refine ⟨fun M U => (e M U).trans (f M U).symm, ?_⟩
  intro M M' U U' a b c ha hc s
  apply (f M' U').injective
  simp [ha, hc]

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

/-- **A module on a chart from its sections on the slice.** If the sections of modules on a scheme
chart `W` over opens are the sections of modules on the slice over the images of the charts of those
opens, then the modules on the étale site of `W` that the slice gives have the same sections over
opens. -/
theorem exists_chartSlice_functorSections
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
    let E : 𝒟 ⥤ SheafOfModules.{1}
        (ringCatSheaf (structureSheafCommRing (schemeStack W).toSchPseudofunctor)) :=
      G ⋙ Sheaf.moduleDirectImage dat.vA ⋙ normalChartSliceModules hX (schemeChartObject w hw)
    ∃ k : ∀ (M : 𝒟) (U : W.Opens),
        Γ(m.obj M, U) ≃+ (E.obj M).val.obj (op ((opensEtaleObjects W).obj U)),
      (∀ {M N : 𝒟} (φ : M ⟶ N) (U : W.Opens) (s : Γ(m.obj M, U)),
        (E.map φ).val.app (op ((opensEtaleObjects W).obj U)) (k M U s) =
          k N U ((m.map φ).app U s)) ∧
      (∀ (M : 𝒟) {U V : W.Opens} (i : U ⟶ V) (s : Γ(m.obj M, V)),
        (E.obj M).val.map ((opensEtaleObjects W).map i).op (k M V s) =
          k M U ((m.obj M).presheaf.map i.op s)) ∧
      ∀ (M : 𝒟) (U : W.Opens) (r : Γ(W, U)) (s : Γ(m.obj M, U)),
        k M U (r • s) =
          (show (ringCatSheaf (structureSheafCommRing (schemeStack W).toSchPseudofunctor)).obj.obj
              (op ((opensEtaleObjects W).obj U)) from
            (toSheafify (etaleTopology (schemeStack W).toSchPseudofunctor)
              (structurePresheaf (schemeStack W).toSchPseudofunctor)).app
                (op ((opensEtaleObjects W).obj U))
              ((representedGlobalSectionsEvaluation U.toScheme).symm
                (W.restrictFunctorΓ.inv.app (op U) r))) • k M U s := by
  intro E
  obtain ⟨f, hfnat, hfres, hfsmul⟩ := exists_chartSlice_opensSections hX v q d w hw dat
  obtain ⟨k, hk⟩ := exists_sections_of_common e (fun M U => f (G.obj M) U)
  refine ⟨k, ?_, ?_, ?_⟩
  · intro M M' φ U s
    exact (hk _ _ _ (fun s => (henat φ U s).symm) (fun x => hfnat (G.map φ) U x) s).symm
  · intro M U V i s
    let kq : Over.mk (q.map (opensChartsArrow hX w hw U)) ⟶
        Over.mk (q.map (opensChartsArrow hX w hw V)) :=
      Over.homMk (q.map ((opensCharts hX w hw).map i))
        ((q.map_comp _ _).symm.trans (congrArg q.map (opensCharts_map_arrow hX w hw i)))
    exact (hk _ _ _ (fun s => (heres M i kq rfl s).symm)
      (fun x => hfres (G.obj M) i kq rfl x) s).symm
  · intro M U r s
    exact hk _ _ _ (fun s => hesmul M U r s) (fun x => hfsmul (G.obj M) U _ x) s

end HodgeAtoms.Stack
