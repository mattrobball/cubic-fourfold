module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.invertible_two_morphism

public noncomputable section

namespace CategoryTheory.Sheaf.RingedToposMorphism

open CategoryTheory CategoryTheory.Sheaf

universe w

/-- The base ring-sheaf comparison `a : g⁻¹(f⁻¹(R)) ⟶ f'⁻¹(R')` induced by a 2-commutative
square of ringed topoi `e : f.comp g ≅ h.comp f'`, together with its factorization
`g⁻¹(f.structureMap) ≫ g.structureMap = a ≫ f'.structureMap`. -/
@[blueprint "ringed_topos_square_base_ring_map"]
def squareBaseRingMap {C D C' D' : Type w}
    [Category.{w} C] [Category.{w} D] [Category.{w} C'] [Category.{w} D']
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {R' : Sheaf J' CommRingCat.{w}} {S' : Sheaf K' CommRingCat.{w}}
    (f : RingedToposMorphism R S)
    (f' : RingedToposMorphism R' S')
    (h : RingedToposMorphism R R')
    (g : RingedToposMorphism S S')
    (e : RingedToposMorphism.Iso (f.comp g) (h.comp f')) :
    { a : (ringedInverseImage g.geometric).obj ((ringedInverseImage f.geometric).obj R) ⟶
        (ringedInverseImage f'.geometric).obj R' //
      (ringedInverseImage g.geometric).map f.structureMap ≫ g.structureMap =
        a ≫ f'.structureMap } := by
  let c := inverseImageCompositionComparison f.geometric g.geometric
  let d := inverseImageCompositionComparison h.geometric f'.geometric
  let k := inverseImageTwoMorphismComparison e.toGeometricIso
  let a : (ringedInverseImage g.geometric).obj ((ringedInverseImage f.geometric).obj R) ⟶
      (ringedInverseImage f'.geometric).obj R' :=
    c.inv.app R ≫ k.hom.app R ≫ d.hom.app R ≫
      (ringedInverseImage f'.geometric).map h.structureMap
  refine ⟨a, (cancel_epi (c.hom.app R)).mp ?_⟩
  have he := e.structureMap_compat
  change k.hom.app R ≫ (d.hom.app R ≫
      (ringedInverseImage f'.geometric).map h.structureMap ≫ f'.structureMap) =
    c.hom.app R ≫ ((ringedInverseImage g.geometric).map f.structureMap ≫ g.structureMap) at he
  rw [← he]
  simp only [a, Category.assoc, Iso.hom_inv_id_app_assoc]
  exact ((Category.assoc (k.hom.app R)
      (d.hom.app R ≫ (ringedInverseImage f'.geometric).map h.structureMap) f'.structureMap).trans
    (congrArg (fun m => k.hom.app R ≫ m)
      (Category.assoc (d.hom.app R) ((ringedInverseImage f'.geometric).map h.structureMap)
        f'.structureMap))).symm

end CategoryTheory.Sheaf.RingedToposMorphism
