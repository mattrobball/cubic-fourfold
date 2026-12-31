module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_identity.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.square_base_ring_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comparison_helpers
public section
open CategoryTheory CategoryTheory.Sheaf RingedToposMorphism
namespace HodgeAtoms.Stack
universe w

/-- In the reflexive square on a composite, the direct image comparison
is the identity and the base ring comparison is the pulled back first structure map. -/
theorem squareBaseRingMap_diagonal
    {C D E : Type w} [SmallCategory C] [SmallCategory D] [SmallCategory E]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {M : GrothendieckTopology E}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf M CommRingCat.{w}}
    (f : RingedToposMorphism R S) (g : RingedToposMorphism S T) :
    let e := RingedToposMorphism.Iso.refl (f.comp g)
    e.toGeometricIso.beta = CategoryTheory.Iso.refl (f.comp g).geometric.R ∧
    (squareBaseRingMap f g f g e).val = (ringedInverseImage g.geometric).map f.structureMap := by
  intro e
  constructor
  · let F := (f.comp g).geometric
    have h := e.toGeometricIso.counit_compat
    have ha : e.toGeometricIso.alpha = CategoryTheory.Iso.refl F.L :=
      RingedToposMorphism.Iso.refl_alpha _
    rw [ha] at h
    apply CategoryTheory.Iso.ext
    apply NatTrans.ext
    funext X
    apply (F.adj.homEquiv _ X).symm.injective
    erw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit,
      CategoryTheory.Iso.refl_hom, NatTrans.id_app, CategoryTheory.Functor.map_id, Category.id_comp]
    have ht := congr_app h X
    erw [NatTrans.comp_app, NatTrans.comp_app, CategoryTheory.Functor.whiskerRight_app, CategoryTheory.Functor.whiskerLeft_app,
      CategoryTheory.Iso.refl_hom, NatTrans.id_app, Category.id_comp] at ht
    exact ht
  · have ht : inverseImageTwoMorphismComparison e.toGeometricIso =
        CategoryTheory.Iso.refl (ringedInverseImage (f.comp g).geometric) :=
      twoMorphismComparisonFunctoriality.1 _
    rw [squareBaseRingMap_val, ht]
    erw [CategoryTheory.Iso.refl_hom, NatTrans.id_app, Category.id_comp]
    exact (inverseImageCompositionComparison f.geometric g.geometric).inv_hom_id_app_assoc R _

end HodgeAtoms.Stack
