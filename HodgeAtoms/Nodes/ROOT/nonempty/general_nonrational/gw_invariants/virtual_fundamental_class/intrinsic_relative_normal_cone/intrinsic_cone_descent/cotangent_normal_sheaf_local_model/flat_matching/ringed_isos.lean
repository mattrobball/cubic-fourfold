module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.ringedCotangentCompositionChainMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.square_base_ring_map.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smooth_exact_cochain

public section
open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe w

theorem isIso_squareBaseRingMap_of_structureMap {C D C' D' : Type w}
    [Category.{w} C] [Category.{w} D] [Category.{w} C'] [Category.{w} D']
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {R' : Sheaf J' CommRingCat.{w}} {S' : Sheaf K' CommRingCat.{w}}
    (f : RingedToposMorphism R S)
    (f' : RingedToposMorphism R' S')
    (h : RingedToposMorphism R R')
    (g : RingedToposMorphism S S')
    (e : RingedToposMorphism.Iso (f.comp g) (h.comp f')) [IsIso h.structureMap] :
    IsIso (RingedToposMorphism.squareBaseRingMap f f' h g e).1 := by
  rw [RingedToposMorphism.squareBaseRingMap_val]
  let i := ((RingedToposMorphism.inverseImageCompositionComparison f.geometric g.geometric).app R).symm ≪≫
    (RingedToposMorphism.inverseImageTwoMorphismComparison e.toGeometricIso).app R ≪≫
    (RingedToposMorphism.inverseImageCompositionComparison h.geometric f'.geometric).app R ≪≫
    (ringedInverseImage f'.geometric).mapIso (asIso h.structureMap)
  exact (inferInstance : IsIso i.hom)

set_option backward.isDefEq.respectTransparency false in
theorem ringedDoublePullback_isIso_of_exact
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {RU : Sheaf J CommRingCat.{w}} {RB : Sheaf K CommRingCat.{w}}
    (εB : Sheaf.RingedToposMorphism RU RB)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf RU))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf RB))]
    [PreservesFiniteLimits (Sheaf.modulePullback RU RB εB)]
    {M G : SheafOfModules.{w} (ringCatSheaf RU)} (d : M ⟶ G) :
    let EU := SheafOfModules.{w} (ringCatSheaf RU)
    let pullB := Sheaf.modulePullback RU RB εB
    letI : pullB.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso RU RB εB).choose
    IsIso ((Sheaf.ringedToposPullbackCochainComparison RU RB εB).app
        ((cochainDoubleFunctor EU (-1)).obj (Arrow.mk d)) ≫
      DerivedCategory.Q.map ((cochainDoubleFunctor_mapComplex pullB (-1)).choose.inv.app (Arrow.mk d))) := by
  intro EU pullB
  have := (Sheaf.modulePullbackDirectImageAdjunction RU RB εB).leftAdjoint_preservesColimits
  have := exactPullbackCochainComparison_isIso RU RB εB
  infer_instance

end HodgeAtoms.Stack
