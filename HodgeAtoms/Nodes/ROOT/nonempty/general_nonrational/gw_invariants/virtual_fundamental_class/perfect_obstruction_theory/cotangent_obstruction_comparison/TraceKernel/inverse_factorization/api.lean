module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.identity_boundary.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.right_unitor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api
public section
open CategoryTheory CategoryTheory.Sheaf
namespace HodgeAtoms.Stack
universe w
set_option backward.isDefEq.respectTransparency false in
open RingedToposMorphism in
/-- Pasting an inverse image with a map of rings on the same site
has the original composite as its base map. -/
theorem traceKernel_inverse_right_map
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (p : GeometricMorphism J K)
    {X : Sheaf J CommRingCat.{w}} {Y Z : Sheaf K CommRingCat.{w}}
    (m : (ringedInverseImage p).obj X ⟶ Y) (n : Y ⟶ Z) :
    let t := geometricIsoFromInverseImage (f := p)
      (g := GeometricMorphism.comp p (GeometricMorphism.id K))
      (CategoryTheory.Functor.rightUnitor p.L).symm
    (inverseImageTwoMorphismComparison t).hom.app X ≫
        (inverseImageCompositionComparison p (GeometricMorphism.id K)).hom.app X ≫
        (ringedInverseImage (GeometricMorphism.id K)).map m ≫
          (inverseImageIdentityComparison K).hom.app Y ≫ n = m ≫ n := by
    intro t
    let k : RingedToposMorphism X Y := ⟨p, m⟩
    have h := (ringedToposIsoSymm (rightUnitor k)).structureMap_compat
    rw [ringedToposIsoSymm_toGeometricIso] at h
    change (inverseImageTwoMorphismComparison t).hom.app X ≫
        (inverseImageCompositionComparison p (GeometricMorphism.id K)).hom.app X ≫
        (ringedInverseImage (GeometricMorphism.id K)).map m ≫
          (inverseImageIdentityComparison K).hom.app Y = m at h
    simpa only [Category.assoc] using congrArg (· ≫ n) h

set_option backward.isDefEq.respectTransparency false in
open RingedToposMorphism in
/-- Factor a ringed morphism through a comparison of structure rings on
the inverse-image site. The pasted map of base rings is the given one. -/
theorem traceKernel_inverse_factorization
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R A : Sheaf J CommRingCat.{w}} {S T A' P : Sheaf K CommRingCat.{w}}
    (p : RingedToposMorphism R T)
    (c : (ringedInverseImage p.geometric).obj R ⟶ S)
    (β : S ⟶ T) (hβ : c ≫ β = p.structureMap)
    (a : (ringedInverseImage p.geometric).obj A ⟶ A')
    (b : A' ⟶ P) :
    let f : RingedToposMorphism R S := ⟨p.geometric, c⟩
    let g := ringedToposMorphismOfRingMap β
    ∃ σ : RingedToposMorphism.Iso p (f.comp g),
      a ≫ b = (inverseImageTwoMorphismComparison σ.toGeometricIso).hom.app A ≫
        (inverseImageCompositionComparison f.geometric g.geometric).hom.app A ≫
        (ringedInverseImage g.geometric).map a ≫
          (inverseImageIdentityComparison K).hom.app A' ≫ b := by
  intro f g
  let t := geometricIsoFromInverseImage (f := p.geometric)
    (g := GeometricMorphism.comp p.geometric (GeometricMorphism.id K))
    (CategoryTheory.Functor.rightUnitor p.geometric.L).symm
  exact ⟨RingedToposMorphism.Iso.mk t ((traceKernel_inverse_right_map p.geometric c β).trans hβ), (traceKernel_inverse_right_map p.geometric a b).symm⟩

end HodgeAtoms.Stack
