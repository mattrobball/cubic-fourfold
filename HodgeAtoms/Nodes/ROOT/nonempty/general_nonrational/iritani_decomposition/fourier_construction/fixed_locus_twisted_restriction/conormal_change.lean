module
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_etale_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.kernel_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.pullback_top_homology

public section
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe w

/-- A comparison of conormal projections in the derived category
induces the given conormal map on ordinary top cohomology. -/
theorem bigJFixed_conormal_change
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {A : Sheaf J CommRingCat.{w}} {B : Sheaf K CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf A))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    (g : RingedToposMorphism A B)
    {L : DerivedCategory (SheafOfModules.{w} (ringCatSheaf A))}
    {L' : DerivedCategory (SheafOfModules.{w} (ringCatSheaf B))}
    {M : SheafOfModules.{w} (ringCatSheaf A)} {M' : SheafOfModules.{w} (ringCatSheaf B)}
    (e : (DerivedCategory.TStructure.t.truncGE (-1)).obj L ≅
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧)
    (e' : (DerivedCategory.TStructure.t.truncGE (-1)).obj L' ≅
      ((DerivedCategory.singleFunctor _ 0).obj M')⟦(1 : ℤ)⟧)
    (d : (ringedToposTotalLeftPullback A B g).obj L ⟶ L')
    (c : (modulePullback A B g).obj M ⟶ M')
    (eq : d ≫ conormalTruncationMap e' =
      (ringedToposTotalLeftPullback A B g).map (conormalTruncationMap e) ≫
        ringedToposSinglePullbackComparison g (-1) _ ≫ (DerivedCategory.singleFunctor _ (-1)).map c) :
    let h := isLE_of_conormalTruncation e
    let h' := isLE_of_conormalTruncation e'
    let k := homologyToSingleAddEquiv _ (-1) h _ (conormalTruncationMap e)
    let k' := homologyToSingleAddEquiv _ (-1) h' _ (conormalTruncationMap e')
    (derivedPullbackTopHomologyIso g L (-1) h).inv ≫
      (DerivedCategory.homologyFunctor _ (-1)).map d ≫ k' =
        (modulePullback A B g).map k ≫ c := by
  intro h h' k k'
  have hF := (derivedPullbackTopHomology_isIso g L (-1) h).choose
  have H := congrArg (homologyToSingleAddEquiv _ (-1) hF _) eq
  rw [homologyToSingleAddEquiv_comp h' hF,
      ← Category.assoc ((ringedToposTotalLeftPullback A B g).map _),
      homologyToSingleAddEquiv_comp_single, homologyToSingleAddEquiv_pullback g (-1) h hF,
      Category.assoc] at H
  exact (Iso.inv_comp_eq _).mpr H

end HodgeAtoms.Stack
