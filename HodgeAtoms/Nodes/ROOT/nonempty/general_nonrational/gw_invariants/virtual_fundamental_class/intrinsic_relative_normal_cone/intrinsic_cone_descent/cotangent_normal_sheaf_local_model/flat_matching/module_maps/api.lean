module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.isChartSliceRepresentableComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.isChartSliceRepresentableComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_counit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.section_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.slice_diagrams
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.slice_section_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.chartFlatModuleSection
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.chartFlatModuleSection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.chartNativeFlatOpenSection.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.chartTransportModuleObj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite Limits

universe w t s

theorem chartFlatComparison_unique
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {U : C} {V : D} {B : Over U} {W : Over V}
    [HasWeakSheafify J (Type w)] [HasWeakSheafify K (Type w)]
    [HasWeakSheafify (J.over U) (Type w)] [HasWeakSheafify (K.over V) (Type w)]
    {R : Sheaf J CommRingCat.{w}} {T : Sheaf K CommRingCat.{w}}
    {v : Sheaf.RingedToposMorphism R T}
    {rEt : Sheaf.RingedToposMorphism R (R.over U)}
    {rFl : Sheaf.RingedToposMorphism T (T.over V)}
    {vU : Sheaf.RingedToposMorphism (R.over U) (T.over V)}
    {square : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp rEt vU) (Sheaf.RingedToposMorphism.comp v rFl)}
    {e : rEt.geometric.L ≅ J.overPullback (Type w) U}
    {l : rFl.geometric.L ≅ K.overPullback (Type w) V}
    {a : v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj B.left)) ⟶
      (presheafToSheaf K (Type w)).obj (yoneda.obj W.left)}
    {ρ : vU.geometric.L.obj ((presheafToSheaf (J.over U) (Type w)).obj (yoneda.obj B)) ≅
      (presheafToSheaf (K.over V) (Type w)).obj (yoneda.obj W)}
    {ρ' : vU.geometric.L.obj ((presheafToSheaf (J.over U) (Type w)).obj (yoneda.obj B)) ≅
      (presheafToSheaf (K.over V) (Type w)).obj (yoneda.obj W)}
    (h : isChartSliceRepresentableComparison U V B W R T v rEt rFl vU square e l a ρ)
    (h' : isChartSliceRepresentableComparison U V B W R T v rEt rFl vU square e l a ρ')
    (t : ⊤_ (Sheaf (K.over V) (Type w)) ⟶
      (K.overPullback (Type w) V).obj ((presheafToSheaf K (Type w)).obj (yoneda.obj V)))
    (ht : ∀ (A : Over V) x, t.hom.app (op A) x =
      (toSheafify K (yoneda.obj V)).app (op A.left) A.hom) :
    ρ = ρ' := by
  apply Iso.ext
  have h₁ := ((isChartSliceRepresentableComparison_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp h).w
  have h₂ := ((isChartSliceRepresentableComparison_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp h').w
  exact (chartSliceYonedaProjection_isPullback K W t ht).hom_ext
    (h₁.trans h₂.symm) (terminal.hom_ext _ _)

set_option backward.isDefEq.respectTransparency false in
theorem chartFlatModuleSection_map
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasWeakSheafify J (Type w)] [HasWeakSheafify K (Type w)]
    (R : Sheaf J CommRingCat.{w}) (T : Sheaf K CommRingCat.{w})
    (v : Sheaf.RingedToposMorphism R T) (B : C) (W : D)
    (relative : v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj B)) ≅
      (presheafToSheaf K (Type w)).obj (yoneda.obj W))
    {M M' : SheafOfModules.{w} (ringCatSheaf T)} (φ : M ⟶ M')
    (x : ((Sheaf.moduleDirectImage v).obj M).val.obj (op B)) :
    chartFlatModuleSection R T v B W relative M'
      (((Sheaf.moduleDirectImage v).map φ).val.app (op B) x) =
      φ.val.app (op W) (chartFlatModuleSection R T v B W relative M x) := by
  let L := SheafOfModules.toSheaf (ringCatSheaf T) ⋙ sheafCompose K (forget AddCommGrpCat.{w})
  let d := eqToIso (Sheaf.moduleDirectImage_comp_underlying v)
  let t := relative.inv.hom.app (op W) ((toSheafify K (yoneda.obj W)).app (op W) (𝟙 W))
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg (fun f => f.hom) (d.hom.naturality φ)) (op B)) x
  exact (congrArg (evaluateDirectImageSection (F := L.obj M') v.geometric t) h).trans
    (evaluateDirectImageSection_map v.geometric (L.map φ) t ((d.hom.app M).hom.app (op B) x))

set_option backward.isDefEq.respectTransparency false in
theorem chartFlatModel_native_map
    {C : Type 1} [SmallCategory C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{1}}
    {U U' : Scheme.{0}} (h : U' = U) (p : C ⥤ Over U')
    (G : QuasicoherentSheaf U' ⥤ SheafOfModules.{1} R)
    (e : G ⋙ SheafOfModules.toSheaf R ⋙ sheafToPresheaf _ AddCommGrpCat.{1} ≅
      (SheafOfModules.isQuasicoherent U'.ringCatSheaf).ι ⋙ Scheme.bigPresheafFunctor U' ⋙
        PresheafOfModules.toPresheaf (Scheme.bigRingCatSheaf U').obj ⋙
        (Functor.whiskeringLeft _ _ _).obj p.op ⋙
        (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.uliftFunctor.{1,0})
    {N M : QuasicoherentSheaf U} (φ : N ⟶ M) (V : C) (W : U.Opens)
    (o : IsOpenImmersion (p.obj V).hom) (range : HEq (p.obj V).hom.opensRange W)
    (s : N.obj.val.obj (op W)) :
    let H : QuasicoherentSheaf U ⥤ SheafOfModules.{1} R := h ▸ G
    let ev := fun (P : QuasicoherentSheaf U) (t : (H.obj P).val.obj (op V)) =>
      (e.hom.app (h.symm ▸ P)).app (op V)
        ((eqToHom (congrArg (fun A => A.val.obj (op V)) (chartTransportModuleObj h G P))) t)
    ∀ t, ev N t = ULift.up (chartNativeFlatOpenSection h (p.obj V) N W o range s) →
      ev M ((H.map φ).val.app (op V) t) =
        ULift.up (chartNativeFlatOpenSection h (p.obj V) M W o range (φ.hom.val.app (op W) s)) := by
  subst U'
  intro H ev t ht
  have a : (⊤ : (p.obj V).left.Opens) ≤ (p.obj V).hom ⁻¹ᵁ W := by
    rw [← eq_of_heq range]
    exact fun x _ => ⟨x, rfl⟩
  change (e.hom.app N).app (op V) t = _ at ht
  have hn := ConcreteCategory.congr_hom (NatTrans.congr_app (e.hom.naturality φ) (op V)) t
  refine hn.trans ?_
  change ULift.up (((Scheme.bigPresheafFunctor U).map φ.hom).app (op (p.obj V))
    (((e.hom.app N).app (op V) t).down)) = _
  rw [ht, chartNativeFlatOpenSection_rfl (p.obj V) N W o range s a,
    chartNativeFlatOpenSection_rfl (p.obj V) M W o range _ a]
  exact congrArg ULift.up (Scheme.Hom.pullbackSectionsLE_naturality (p.obj V).hom N.obj W ⊤ a φ.hom s)

end HodgeAtoms.Stack
