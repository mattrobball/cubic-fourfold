module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartSmoothEnd
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartSmoothEnd
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.singlePullbackIsIsoOfFiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.truncation.normalized

public section
open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- A degree-zero complex with finite locally free homology has the normalized
smooth end determined by any identification of its pulled back homology. -/
theorem exists_chartSmoothEnd {C D : Type u} [SmallCategory C] [SmallCategory D]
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
    (∀ j : ℤ, j ≠ 0 → Limits.IsZero ((DerivedCategory.homologyFunctor _ j).obj L)) →
    SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) (H.obj L) →
    ∀ model : F.obj (H.obj L) ≅ G,
      ∃ e : D.obj L ≅ S.obj G, isChartSmoothEnd g L G model.hom e := by
  intro H F D S hL hH model
  have hge : L.IsGE 0 := by
    rw [DerivedCategory.isGE_iff]
    exact fun j hj => hL j (ne_of_lt hj)
  have hle : L.IsLE 0 := by
    rw [DerivedCategory.isLE_iff]
    exact fun j hj => hL j (ne_of_gt hj)
  obtain ⟨d, hd⟩ := iso_single_of_concentrated_homology (X := L) (n := 0) (Iso.refl (H.obj L))
  have hi := singlePullbackIsIsoOfFiniteLocallyFree R S₀ g (H.obj L) hH
  let e := D.mapIso d ≪≫ asIso (ringedToposSinglePullbackComparison g 0 (H.obj L)) ≪≫
    S.mapIso model
  exact ⟨e, d, hd, rfl⟩

end HodgeAtoms.Stack
