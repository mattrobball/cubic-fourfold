module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_unitor_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.section_comp_eq_of_compat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comparison_helpers
public section
namespace HodgeAtoms.Stack.CotangentLocal
open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Sheaf.RingedToposMorphism
universe w
set_option backward.isDefEq.respectTransparency false in
/-- The comparison for inserting an identity geometric morphism cancels
the composition and identity comparisons on both sides of any map of rings. -/
theorem ringMapSquareUnit {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (g : GeometricMorphism J K) {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (a : (ringedInverseImage g).obj R ⟶ S) :
    let σ := geometricIsoFromInverseImage (f := g)
      (g := GeometricMorphism.comp (GeometricMorphism.id J) g) (Functor.leftUnitor g.L).symm
    let τ := geometricIsoFromInverseImage (f := g)
      (g := GeometricMorphism.comp g (GeometricMorphism.id K)) (Functor.rightUnitor g.L).symm
    a = (inverseImageTwoMorphismComparison σ).hom.app R ≫
      (inverseImageCompositionComparison (GeometricMorphism.id J) g).hom.app R ≫
      (ringedInverseImage g).map ((inverseImageIdentityComparison J).hom.app R) ≫ a ∧
    a = (inverseImageTwoMorphismComparison τ).hom.app R ≫
      (inverseImageCompositionComparison g (GeometricMorphism.id K)).hom.app R ≫
      (ringedInverseImage (GeometricMorphism.id K)).map a ≫
      (inverseImageIdentityComparison K).hom.app S := by
  intro σ τ
  have hi : ∀ (f : GeometricMorphism J K) (e : f.L ≅ g.L),
      (inverseImageTwoMorphismComparison (geometricIsoFromInverseImage (f := g) (g := f)
        e.symm)).hom.app R ≫
      (inverseImageTwoMorphismComparison (geometricIsoFromInverseImage (f := f) (g := g)
        e)).hom.app R = 𝟙 _ := by
    intro f e
    rw [inverseImageTwoMorphismComparison_comp_app, Iso.symm_self_id,
      twoMorphismComparisonFunctoriality.1]
    rfl
  let p : RingedToposMorphism R S := ⟨g, a⟩
  obtain ⟨hl,hr⟩ := ringedUnitorCompatibility p
  constructor
  · have h := congrArg (fun t => (inverseImageTwoMorphismComparison σ).hom.app R ≫ t) hl
    rw [← Category.assoc, hi (GeometricMorphism.comp (GeometricMorphism.id J) g) (Functor.leftUnitor g.L), Category.id_comp] at h
    exact h
  · have h := congrArg (fun t => (inverseImageTwoMorphismComparison τ).hom.app R ≫ t) hr
    rw [← Category.assoc, hi (GeometricMorphism.comp g (GeometricMorphism.id K)) (Functor.rightUnitor g.L), Category.id_comp] at h
    exact h
end HodgeAtoms.Stack.CotangentLocal
