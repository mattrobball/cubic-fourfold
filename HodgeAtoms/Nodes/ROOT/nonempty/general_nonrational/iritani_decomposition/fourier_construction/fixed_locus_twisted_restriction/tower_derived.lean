module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison.two_comp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_adjoint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_realize
import Mathlib.Tactic.CategoryTheory.Slice
public section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Sheaf AlgebraicTopology
open TauCeti.SheafOfModules (ringCatSheaf)
universe w
local notation "cochain" => ComplexShape.up ℤ
set_option backward.isDefEq.respectTransparency false
/-- A compatible comparison of the three cochain maps descends to the derived pullbacks. -/
theorem bigJFixed_tower_derived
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
    (M : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ)
    (N : CochainComplex (SheafOfModules.{w} (ringCatSheaf S)) ℤ)
    (P : CochainComplex (SheafOfModules.{w} (ringCatSheaf T)) ℤ)
    (a : ((modulePullback R S g).mapHomologicalComplex cochain).obj M ⟶ N)
    (b : ((modulePullback S T h).mapHomologicalComplex cochain).obj N ⟶ P)
    (c : ((modulePullback R T f).mapHomologicalComplex cochain).obj M ⟶ P)
    (hc : c = (NatIso.mapHomologicalComplex (modulePullbackTwoIso e) cochain).hom.app M ≫
      (Functor.mapHomologicalComplexCompIso (modulePullbackCompIso g h).symm cochain).inv.app M ≫
      ((modulePullback S T h).mapHomologicalComplex cochain).map a ≫ b) :
    (ringedToposTotalLeftPullback S T h).map
        ((ringedToposPullbackCochainComparison R S g).app M ≫ DerivedCategory.Q.map a) ≫
      (ringedToposPullbackCochainComparison S T h).app N ≫ DerivedCategory.Q.map b =
    (totalPullbackCompositionComparison g h).inv.app (DerivedCategory.Q.obj M) ≫
      (totalPullbackTwoMorphismComparison e).inv.app (DerivedCategory.Q.obj M) ≫
      (ringedToposPullbackCochainComparison R T f).app M ≫ DerivedCategory.Q.map c := by
  apply (cancel_epi ((totalPullbackCompositionComparison g h).hom.app (DerivedCategory.Q.obj M))).mp
  rw [Iso.hom_inv_id_app_assoc]
  apply (cancel_epi ((totalPullbackTwoMorphismComparison e).hom.app (DerivedCategory.Q.obj M))).mp
  rw [Iso.hom_inv_id_app_assoc, Functor.map_comp, Category.assoc]
  have hn := (ringedToposPullbackCochainComparison S T h).naturality a
  dsimp only [Functor.comp_map] at hn
  slice_lhs 4 5 => erw [hn]
  slice_lhs 1 4 => erw [ringedToposPullbackCochainComparison_two_comp g h f e M]
  rw [hc]
  simp only [Functor.map_comp,Category.assoc]

end HodgeAtoms.Stack
