module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child3_public.totalPullbackCompositionComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5_public.totalPullbackTwoMorphismComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.derived_pullback_homology_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.derived_pullback_homology_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison.two_comp
import StacksFrontier.Algebra.Homology.ShortComplex.MapHomologyComp
import Mathlib.CategoryTheory.Abelian.Exact
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cochain_normalization

public section
open CategoryTheory CategoryTheory.Sheaf TauCeti.SheafOfModules HodgeAtoms.Stack
namespace HodgeAtoms
universe w
set_option backward.isDefEq.respectTransparency false
local notation "cochain" => ComplexShape.up ℤ

/-- Combine the two ordinary comparison isomorphisms on cochains. -/
theorem actionCochainComparisonComp
    {C D E : Type w} [SmallCategory C] [SmallCategory D] [SmallCategory E]
    {J : GrothendieckTopology C} {I : GrothendieckTopology D} {H : GrothendieckTopology E}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [I.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify I AddCommGrpCat.{w}] [I.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf I CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
    (g : RingedToposMorphism R S) (h : RingedToposMorphism S T)
    (f : RingedToposMorphism R T) (e : RingedToposMorphism.Iso f (RingedToposMorphism.comp g h))
    [(modulePullback R S g).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R S g).mapHomotopyCategory cochain ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ cochain)]
    [(modulePullback S T h).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback S T h).mapHomotopyCategory cochain ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ cochain)]
    [(modulePullback R T f).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R T f).mapHomotopyCategory cochain ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ cochain)]
    [(modulePullback R T (RingedToposMorphism.comp g h)).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R T (RingedToposMorphism.comp g h)).mapHomotopyCategory cochain ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ cochain)]
    (M : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ) :
    let t := modulePullbackTwoIso.{w} e ≪≫ modulePullbackCompIso.{w} g h
    let v := totalPullbackTwoMorphismComparison.{w} e ≪≫ totalPullbackCompositionComparison.{w} g h
    v.hom.app (DerivedCategory.Q.obj M) ≫
        (ringedToposTotalLeftPullback S T h).map
          ((ringedToposPullbackCochainComparison R S g).app M) ≫
        (ringedToposPullbackCochainComparison S T h).app
          (((modulePullback R S g).mapHomologicalComplex cochain).obj M) =
      (ringedToposPullbackCochainComparison R T f).app M ≫
        DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso t.symm cochain).inv.app M) := by
  intro t v
  have H := ringedToposPullbackCochainComparison_two_comp g h f e M
  rw [← DerivedCategory.Q.map_comp] at H
  dsimp only [v, Iso.trans_hom, NatTrans.comp_app]
  rw [Category.assoc, H]
  congr 2

end HodgeAtoms
