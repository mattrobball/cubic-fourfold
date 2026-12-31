module
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartSmoothEnd
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartSmoothEnd
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison.api
import StacksFrontier.Algebra.Homology.DerivedCategory.HomEqualDegree

public section
open CategoryTheory DerivedCategory
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe u

/-- A normalized smooth endpoint evaluated on an augmented connective
object depends only on the map on degree zero homology. -/
theorem chartAbsolute_smooth {C D : Type u} [SmallCategory C] [SmallCategory D]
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
    (G : SheafOfModules.{u} (ringCatSheaf S₀))
    (K₀ : DerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf R))) [DerivedCategory.IsLE K₀ 0]
    (Ω : SheafOfModules.{u} (ringCatSheaf R))
    (a : K₀ ⟶ (singleFunctor _ 0).obj Ω) (m : K₀ ⟶ L) :
    let H := homologyFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0
    let F := Sheaf.modulePullback R S₀ g
    let D := Sheaf.ringedToposTotalLeftPullback R S₀ g
    let S := singleFunctor (SheafOfModules.{u} (ringCatSheaf S₀)) 0
    ∀ (μ : F.obj (H.obj L) ⟶ G) (e : D.obj L ≅ S.obj G),
      isChartSmoothEnd g L G μ e →
      IsIso (H.map a) →
      ∃ z : Ω ⟶ H.obj L,
        (H.map a ≫ (singleFunctorCompHomologyFunctorIso _ 0).hom.app Ω) ≫ z = H.map m ∧
        D.map m ≫ e.hom = D.map a ≫ ringedToposSinglePullbackComparison g 0 Ω ≫
          S.map (F.map z ≫ μ) := by
  intro H F D S μ e he ha
  obtain ⟨d, hd, he⟩ := he
  let u := singleFunctorCompHomologyFunctorIso (SheafOfModules.{u} (ringCatSheaf R)) 0
  let z : Ω ⟶ H.obj L := (u.inv.app Ω) ≫ inv (H.map a) ≫ H.map m
  have hz : (H.map a ≫ u.hom.app Ω) ≫ z = H.map m := by
    simp only [z, Category.assoc, Iso.hom_inv_id_app_assoc, IsIso.hom_inv_id_assoc]
  have h : m ≫ d.hom = a ≫ (singleFunctor _ 0).map z := by
    apply Stacks.DerivedCategory.injective_homologyFunctor_map_of_isLE_of_isGE _ _ 0
    apply (cancel_mono (u.hom.app (H.obj L))).mp
    change H.map (m ≫ d.hom) ≫ _ = H.map (a ≫ (singleFunctor _ 0).map z) ≫ _
    rw [H.map_comp, H.map_comp, Category.assoc, hd, Category.comp_id, Category.assoc,
      show H.map ((singleFunctor _ 0).map z) ≫ u.hom.app _ = u.hom.app Ω ≫ z from
        u.hom.naturality z, ← Category.assoc, hz]
  refine ⟨z, hz, ?_⟩
  rw [he, ← Category.assoc, ← D.map_comp, h, D.map_comp, Category.assoc, ← Category.assoc
    (D.map ((singleFunctor _ 0).map z)), ringedToposSinglePullbackComparison_naturality,
    Category.assoc, S.map_comp]
end HodgeAtoms.Stack
