module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.invertible_two_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.ringMapUnit
public section
namespace HodgeAtoms.Stack.CotangentLocal
open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Sheaf.RingedToposMorphism
universe w
set_option backward.isDefEq.respectTransparency false in
/-- A compatible map of ring sheaf arrows on a geometric morphism gives
ringed comparison cells with both composites, preserving all base ring maps. -/
theorem ringMapSquareCells {D D' : Type w} [SmallCategory D] [SmallCategory D']
    {J : GrothendieckTopology D} {K : GrothendieckTopology D'}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {B C : Sheaf J CommRingCat.{w}} {B' C' : Sheaf K CommRingCat.{w}}
    (β : B ⟶ C) (β' : B' ⟶ C') (g : RingedToposMorphism C C')
    (b : (ringedInverseImage g.geometric).obj B ⟶ B')
    (h : (ringedInverseImage g.geometric).map β ≫ g.structureMap = b ≫ β') :
    let f : RingedToposMorphism B B' := ⟨g.geometric, b⟩
    let p : RingedToposMorphism B C' := ⟨g.geometric, b ≫ β'⟩
    let i := ringedToposMorphismOfRingMap β
    let j := ringedToposMorphismOfRingMap β'
    ∃ (σ : RingedToposMorphism.Iso p (i.comp g)) (τ : RingedToposMorphism.Iso p (f.comp j)),
    ∀ {A : Sheaf J CommRingCat.{w}} {A' : Sheaf K CommRingCat.{w}}
      (a : (ringedInverseImage g.geometric).obj A ⟶ A'),
    a = (inverseImageTwoMorphismComparison σ.toGeometricIso).hom.app A ≫
      (inverseImageCompositionComparison i.geometric g.geometric).hom.app A ≫
      (ringedInverseImage g.geometric).map ((inverseImageIdentityComparison J).hom.app A) ≫ a ∧
    a = (inverseImageTwoMorphismComparison τ.toGeometricIso).hom.app A ≫
      (inverseImageCompositionComparison f.geometric j.geometric).hom.app A ≫
      (ringedInverseImage j.geometric).map a ≫ (inverseImageIdentityComparison K).hom.app A' := by
  intro f p i j
  let σ := geometricIsoFromInverseImage (f := g.geometric)
    (g := GeometricMorphism.comp (GeometricMorphism.id J) g.geometric) (Functor.leftUnitor g.geometric.L).symm
  let τ := geometricIsoFromInverseImage (f := g.geometric)
    (g := GeometricMorphism.comp g.geometric (GeometricMorphism.id K)) (Functor.rightUnitor g.geometric.L).symm
  refine ⟨⟨σ, ?_⟩, ⟨τ, ?_⟩, fun a => ringMapSquareUnit g.geometric a⟩
  · have eq := (ringMapSquareUnit g.geometric (b ≫ β')).1
    rw [← h] at eq
    simpa only [i, p, comp_structureMap, ringedToposMorphismOfRingMap, σ, Functor.map_comp, Category.assoc, h]
      using! eq.symm
  · have eq := congrArg (fun t => t ≫ β') (ringMapSquareUnit g.geometric b).2
    simpa only [f, j, p, comp_structureMap, ringedToposMorphismOfRingMap, τ, Category.assoc] using! eq.symm
end HodgeAtoms.Stack.CotangentLocal
