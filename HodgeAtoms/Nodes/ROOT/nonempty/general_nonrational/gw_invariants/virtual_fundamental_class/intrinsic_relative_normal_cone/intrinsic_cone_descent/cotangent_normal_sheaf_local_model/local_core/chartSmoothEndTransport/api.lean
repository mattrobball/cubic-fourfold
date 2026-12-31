module
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartSmoothEnd
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartSmoothEnd
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison.api
public section
open CategoryTheory DerivedCategory
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false in
theorem isChartSmoothEnd_transport {C D : Type u} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {R : Sheaf J CommRingCat.{u}} {S₀ : Sheaf K CommRingCat.{u}}
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf R))]
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf S₀))]
    (g : Sheaf.RingedToposMorphism R S₀)
    (L : DerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf R)))
    (G : SheafOfModules.{u} (ringCatSheaf S₀)) :
    let H := DerivedCategory.homologyFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0
    let F := Sheaf.modulePullback R S₀ g
    let D := Sheaf.ringedToposTotalLeftPullback R S₀ g
    let S := DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf S₀)) 0
    ∀ (μ : F.obj (H.obj L) ⟶ G) (sm : D.obj L ≅ S.obj G),
      isChartSmoothEnd g L G μ sm →
      ∀ (L' : DerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf R))) (i : L ≅ L'),
        isChartSmoothEnd g L' G (F.map (H.map i.inv) ≫ μ) (D.mapIso i.symm ≪≫ sm) := by
  intro H F D S μ sm hs L' i
  obtain ⟨d,hd,he⟩ := hs
  let A := SheafOfModules.{u} (ringCatSheaf R)
  let T := DerivedCategory.singleFunctor A 0
  let c := DerivedCategory.singleFunctorCompHomologyFunctorIso A 0
  refine ⟨i.symm ≪≫ d ≪≫ T.mapIso (H.mapIso i), ?_, ?_⟩
  · have hn : H.map (T.map (H.map i.hom)) ≫ c.hom.app (H.obj L') =
        c.hom.app (H.obj L) ≫ H.map i.hom := c.hom.naturality _
    change H.map (i.inv ≫ d.hom ≫ T.map (H.map i.hom)) ≫ c.hom.app (H.obj L') = _
    simp only [Functor.map_comp, Category.assoc]
    rw [hn, ← Category.assoc (H.map d.hom), hd, Category.id_comp, ← H.map_comp,
      Iso.inv_hom_id, H.map_id]
  · change D.map i.inv ≫ sm.hom = D.map (i.inv ≫ d.hom ≫ T.map (H.map i.hom)) ≫
      ringedToposSinglePullbackComparison g 0 (H.obj L') ≫ S.map (F.map (H.map i.inv) ≫ μ)
    have hn : D.map (T.map (H.map i.hom)) ≫ ringedToposSinglePullbackComparison g 0 (H.obj L') =
        ringedToposSinglePullbackComparison g 0 (H.obj L) ≫ S.map (F.map (H.map i.hom)) :=
      ringedToposSinglePullbackComparison_naturality g 0 _
    rw [he, D.map_comp, D.map_comp, Category.assoc, Category.assoc,
      ← Category.assoc (D.map (T.map (H.map i.hom))), hn, Category.assoc,
      ← S.map_comp, ← Category.assoc (F.map (H.map i.hom)), ← F.map_comp, ← H.map_comp, Iso.hom_inv_id,
      H.map_id, F.map_id, Category.id_comp]
end HodgeAtoms.Stack
