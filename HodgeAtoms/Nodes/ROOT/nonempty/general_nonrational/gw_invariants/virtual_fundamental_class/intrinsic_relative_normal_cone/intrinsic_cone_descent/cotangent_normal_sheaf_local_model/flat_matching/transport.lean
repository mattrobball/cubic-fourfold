module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartFibreEquivalence_of_chosen
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_ringed_topos_choice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_conormal_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.triangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.normalChartEtaleModule
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.model
public section
open CategoryTheory.Pretriangulated
open CategoryTheory Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack.CotangentLocal

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem distinguished_conormal_transport {E : Type*} [Category* E] [Abelian E]
    [HasDerivedCategory.{1} E] {M G M' G' : E} {d : M ⟶ G} {d' : M' ⟶ G'}
    (x : M ≅ M') (y : G ≅ G') (h : d ≫ y.hom = x.hom ≫ d')
    {P U I : DerivedCategory.{1} E} (f : P ⟶ U) (g : U ⟶ I)
    (smooth : P ≅ (DerivedCategory.singleFunctor E 0).obj G)
    (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj I ≅
      ((DerivedCategory.singleFunctor E 0).obj M)⟦(1 : ℤ)⟧) :
    let S := DerivedCategory.singleFunctor E 0
    let π := (DerivedCategory.TStructure.t.truncGEπ (-1)).app I
    Triangle.mk f g (π ≫ closed.hom ≫ (S.map d)⟦(1 : ℤ)⟧' ≫ smooth.inv⟦(1 : ℤ)⟧') ∈
        distTriang (DerivedCategory.{1} E) →
      ∃ (smooth' : P ≅ S.obj G')
        (closed' : (DerivedCategory.TStructure.t.truncGE (-1)).obj I ≅ (S.obj M')⟦(1 : ℤ)⟧),
        Triangle.mk f g (π ≫ closed'.hom ≫ (S.map d')⟦(1 : ℤ)⟧' ≫ smooth'.inv⟦(1 : ℤ)⟧') ∈
          distTriang (DerivedCategory.{1} E) := by
  intro S π ht
  let T := shiftFunctor (DerivedCategory.{1} E) (1 : ℤ)
  refine ⟨smooth ≪≫ S.mapIso y, closed ≪≫ T.mapIso (S.mapIso x), ?_⟩
  have he : S.map x.hom ≫ S.map d' ≫ S.map y.inv ≫ smooth.inv = S.map d ≫ smooth.inv := by
    rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, ← h,
      CategoryTheory.Functor.map_comp, Category.assoc, ← Category.assoc (S.map y.hom),
      ← CategoryTheory.Functor.map_comp, y.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
  change Triangle.mk f g (π ≫ (closed.hom ≫ T.map (S.map x.hom)) ≫ T.map (S.map d') ≫
    T.map (S.map y.inv ≫ smooth.inv)) ∈ _
  rw [Category.assoc, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
    he, CategoryTheory.Functor.map_comp]
  exact ht

end HodgeAtoms.Stack.CotangentLocal
