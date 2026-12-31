module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_canonical
import all HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_canonical
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.left_unitor
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.square_base_ring_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change.api

public section
namespace HodgeAtoms
open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf.RingedToposMorphism
attribute [local instance] cechSiteHasDerivedCategory _root_.Child1
universe w u

set_option backward.isDefEq.respectTransparency false in
private theorem bigJFixed_left_unit
    {C D E : Type w} [SmallCategory C] [SmallCategory D] [SmallCategory E]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology E}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
    (f : RingedToposMorphism R S) (g : RingedToposMorphism S T) :
    (squareBaseRingMap f (f.comp g) (RingedToposMorphism.id _) g
      (ringedToposIsoSymm (RingedToposMorphism.leftUnitor (f.comp g)))).1 =
      (inverseImageCompositionComparison f.geometric g.geometric).inv.app R := by
  let p : RingedToposMorphism R ((ringedInverseImage (f.comp g).geometric).obj R) :=
    ⟨(f.comp g).geometric, 𝟙 _⟩
  have h := (ringedToposIsoSymm (RingedToposMorphism.leftUnitor p)).structureMap_compat
  change (inverseImageTwoMorphismComparison
    (ringedToposIsoSymm (RingedToposMorphism.leftUnitor (f.comp g))).toGeometricIso).hom.app R ≫
    (inverseImageCompositionComparison (RingedToposMorphism.id R).geometric
      (f.comp g).geometric).hom.app R ≫
    (ringedInverseImage (f.comp g).geometric).map (RingedToposMorphism.id R).structureMap ≫
    𝟙 _ = 𝟙 _ at h
  rw [Category.comp_id] at h
  rw [squareBaseRingMap_val, ← Category.comp_id
    ((inverseImageCompositionComparison f.geometric g.geometric).inv.app R)]
  exact congrArg ((inverseImageCompositionComparison f.geometric g.geometric).inv.app R ≫ ·) h

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

set_option backward.isDefEq.respectTransparency false in
/-- The first cotangent map for composable Čech maps is base change
over the identity with the inverse left unitor. -/
theorem bigJFixed_cech_first {U V T : SemiSimplexCategoryᵒᵖ ⥤ Spaces.AlgSpace.{u}}
    (t : U ⟶ V) (d : T ⟶ U) :
    cechCompositeCotangentMap t d =
      ringedToposCotangentBaseChange.{u + 1} (Ringed t) ((Ringed t).comp (Ringed d))
        (RingedToposMorphism.id _) (Ringed d)
        (ringedToposIsoSymm (RingedToposMorphism.leftUnitor _)) := by
  rw [ringedToposCotangentBaseChange_def]
  unfold cechCompositeCotangentMap
  dsimp only
  congr 1
  exact (bigJFixed_left_unit (Ringed t) (Ringed d)).symm

end HodgeAtoms
