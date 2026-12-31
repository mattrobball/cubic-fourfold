module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.left_unitor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.square_base_ring_map.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.left_unitor
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm

public section
namespace HodgeAtoms
open CategoryTheory CategoryTheory.Sheaf HodgeAtoms.Stack
open CategoryTheory.Sheaf.RingedToposMorphism
universe w
set_option backward.isDefEq.respectTransparency false
variable {C D E T : Type w} [SmallCategory C] [SmallCategory D] [SmallCategory E] [SmallCategory T]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {L : GrothendieckTopology E} {M : GrothendieckTopology T}
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
  {A : Sheaf L CommRingCat.{w}} {B : Sheaf M CommRingCat.{w}}

/-- The base ring map of a square factors through the inverse image
for any intermediate identification of the composite. -/
theorem bigJFixed_square_paste
    (F : RingedToposMorphism R A) (p : RingedToposMorphism A B)
    (H : RingedToposMorphism R B) (q : RingedToposMorphism R S)
    (G : RingedToposMorphism S B)
    (δ : RingedToposMorphism.Iso (F.comp p) H)
    (e : RingedToposMorphism.Iso H (q.comp G)) :
    let k := (inverseImageTwoMorphismComparison e.toGeometricIso).hom.app R ≫
      (inverseImageCompositionComparison q.geometric G.geometric).hom.app R ≫
      (ringedInverseImage G.geometric).map q.structureMap
    k ≫ G.structureMap = H.structureMap ∧
      (squareBaseRingMap F H (RingedToposMorphism.id _) p
        (δ.trans (ringedToposIsoSymm (RingedToposMorphism.leftUnitor H)))).1 ≫ k =
      (squareBaseRingMap F G q p (δ.trans e)).1 := by
  intro k
  constructor
  · dsimp only [k]
    rw [Category.assoc, Category.assoc]
    exact e.structureMap_compat
  let z := ringedToposIsoSymm (RingedToposMorphism.leftUnitor H)
  let F₀ : RingedToposMorphism R ((ringedInverseImage H.geometric).obj R) :=
    ⟨H.geometric, 𝟙 _⟩
  have hu := (ringedToposIsoSymm (RingedToposMorphism.leftUnitor F₀)).structureMap_compat
  change (inverseImageTwoMorphismComparison z.toGeometricIso).hom.app R ≫
    (inverseImageCompositionComparison (RingedToposMorphism.id R).geometric H.geometric).hom.app R ≫
    (ringedInverseImage H.geometric).map (RingedToposMorphism.id R).structureMap ≫ 𝟙 _ = 𝟙 _ at hu
  rw [Category.comp_id] at hu
  have hz : inverseImageTwoMorphismComparison (δ.trans z).toGeometricIso =
      inverseImageTwoMorphismComparison δ.toGeometricIso ≪≫
      inverseImageTwoMorphismComparison z.toGeometricIso :=
    twoMorphismComparisonFunctoriality.2 _ _ _ δ.toGeometricIso z.toGeometricIso
  have he : inverseImageTwoMorphismComparison (δ.trans e).toGeometricIso =
      inverseImageTwoMorphismComparison δ.toGeometricIso ≪≫
      inverseImageTwoMorphismComparison e.toGeometricIso :=
    twoMorphismComparisonFunctoriality.2 _ _ _ δ.toGeometricIso e.toGeometricIso
  rw [squareBaseRingMap_val, squareBaseRingMap_val, he, hz]
  dsimp only [CategoryTheory.Iso.trans_hom, NatTrans.comp_app, k]
  rw [Category.assoc ((inverseImageTwoMorphismComparison δ.toGeometricIso).hom.app R)
    ((inverseImageTwoMorphismComparison z.toGeometricIso).hom.app R), hu]
  simp only [Category.assoc, Category.id_comp, Category.comp_id]

end HodgeAtoms
