module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartSmoothEnd
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartSmoothEnd
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.singlePullbackIsIsoOfFiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.truncation.normalized

public section
open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack.CotangentLocal

universe u
set_option backward.isDefEq.respectTransparency false

/-- A smooth end over a finite locally free degree-zero module is induced by a module isomorphism. -/
theorem isIso_smoothProjection_module {C D : Type u} [SmallCategory C] [SmallCategory D]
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
    SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) (H.obj L) →
    ∀ (p : F.obj (H.obj L) ⟶ G) (e : D.obj L ≅ S.obj G),
      isChartSmoothEnd g L G p e → IsIso p := by
  intro H F D S hH p e he
  unfold isChartSmoothEnd at he
  obtain ⟨d, _, hd⟩ := he
  have hi := singlePullbackIsIsoOfFiniteLocallyFree R S₀ g (H.obj L) hH
  have hh : S.map p = inv (ringedToposSinglePullbackComparison g 0 (H.obj L)) ≫
      inv (D.map d.hom) ≫ e.hom := by
    rw [hd, IsIso.inv_hom_id_assoc, IsIso.inv_hom_id_assoc]
  have : IsIso (S.map p) := by rw [hh]; infer_instance
  exact isIso_of_reflects_iso p S

end HodgeAtoms.Stack.CotangentLocal
