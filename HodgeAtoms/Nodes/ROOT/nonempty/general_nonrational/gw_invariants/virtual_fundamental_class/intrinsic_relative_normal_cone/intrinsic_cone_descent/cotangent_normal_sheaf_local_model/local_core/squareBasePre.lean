module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.square_base_ring_map.api
public section
namespace HodgeAtoms.Stack.CotangentLocal
open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Sheaf.RingedToposMorphism
universe w
set_option backward.isDefEq.respectTransparency false in
/-- A square on rings over the top of a square of ringed topoi pulls back to
a commuting square over the base ring comparison. -/
theorem squareBaseRingMap_precomposition {C D C' D' : Type w}
    [Category.{w} C] [Category.{w} D] [Category.{w} C'] [Category.{w} D']
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {R' : Sheaf J' CommRingCat.{w}} {S' : Sheaf K' CommRingCat.{w}}
    (f : RingedToposMorphism R S)
    (f' : RingedToposMorphism R' S')
    (h : RingedToposMorphism R R')
    (g : RingedToposMorphism S S')
    (e : RingedToposMorphism.Iso (f.comp g) (h.comp f'))
    {A : Sheaf J CommRingCat.{w}} {A' : Sheaf J' CommRingCat.{w}}
    (α : A ⟶ R) (α' : A' ⟶ R') (a : (ringedInverseImage h.geometric).obj A ⟶ A')
    (ha : (ringedInverseImage h.geometric).map α ≫ h.structureMap = a ≫ α') :
    (ringedInverseImage g.geometric).map ((ringedInverseImage f.geometric).map α) ≫
      (squareBaseRingMap f f' h g e).1 =
    ((inverseImageCompositionComparison f.geometric g.geometric).inv.app A ≫
      (inverseImageTwoMorphismComparison e.toGeometricIso).hom.app A ≫
      (inverseImageCompositionComparison h.geometric f'.geometric).hom.app A ≫
      (ringedInverseImage f'.geometric).map a) ≫ (ringedInverseImage f'.geometric).map α' := by
  let σ := (inverseImageCompositionComparison f.geometric g.geometric).symm ≪≫
    inverseImageTwoMorphismComparison e.toGeometricIso ≪≫
    inverseImageCompositionComparison h.geometric f'.geometric
  have hn := σ.hom.naturality α
  simp only [Functor.comp_map] at hn
  rw [squareBaseRingMap_val]
  change _ ≫ (σ.hom.app R ≫ (ringedInverseImage f'.geometric).map h.structureMap) =
    (σ.hom.app A ≫ (ringedInverseImage f'.geometric).map a) ≫ _
  rw [← Category.assoc, hn, Category.assoc, Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp, ha]
end HodgeAtoms.Stack.CotangentLocal
