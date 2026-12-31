module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.ringedCotangentBaseRingMap.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.phiSquare.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.cotangent_transfer_complex_map.api
public section
namespace HodgeAtoms.Stack.CotangentLocal
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
universe w

set_option backward.isDefEq.respectTransparency false in
/-- A comparison after change of base ring descends through an invertible
base ring map to the original cotangent complex. -/
theorem ringedCotangentBaseRingMap_descend
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A P R : Sheaf J CommRingCat.{w}} {A' P' S : Sheaf K CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    (s : A ⟶ R) (s' : A' ⟶ S) (r : P ⟶ R) (r' : P' ⟶ S)
    (k : A ⟶ P) (k' : A' ⟶ P') (hk : s = k ≫ r) (hk' : s' = k' ≫ r')
    (p : RingedToposMorphism R S)
    (a : (ringedInverseImage p.geometric).obj A ⟶ A')
    (b : (ringedInverseImage p.geometric).obj P ⟶ P')
    (ha : (ringedInverseImage p.geometric).map s ≫ p.structureMap = a ≫ s')
    (hb : (ringedInverseImage p.geometric).map r ≫ p.structureMap = b ≫ r')
    (e : a ≫ k' = (ringedInverseImage p.geometric).map k ≫ b)
    [IsIso k]
    {Y : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))}
    {Y' : DerivedCategory (SheafOfModules.{w} (ringCatSheaf S))}
    (c : DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap s) ⟶ Y)
    (c' : DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap s') ⟶ Y')
    (d : DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap r) ⟶ Y)
    (d' : DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap r') ⟶ Y')
    (z : (ringedToposTotalLeftPullback R S p).obj Y ⟶ Y')
    (hd : ringedCotangentBaseRingMap s r k hk ≫ d = c)
    (hd' : ringedCotangentBaseRingMap s' r' k' hk' ≫ d' = c')
    (hs : (ringedToposTotalLeftPullback R S p).map c ≫ z =
      (ringedToposPullbackCochainComparison R S p).app (cotangentCochainComplexOfSheafMap s) ≫
      DerivedCategory.Q.map (cotangentTransferComplexMap s s' p a ha) ≫ c') :
    (ringedToposTotalLeftPullback R S p).map d ≫ z = ringedToposCotangentMap r r' p b hb ≫ d' := by
  have : IsIso (ringedCotangentBaseRingMap s r k hk) := isIso_ringedCotangentBaseRingMap s r k hk
  apply (cancel_epi ((ringedToposTotalLeftPullback R S p).map
    (ringedCotangentBaseRingMap s r k hk))).mp
  rw [← Category.assoc, ← Functor.map_comp, hd, hs,
    ← reassoc_of% (ringedCotangentBaseRingMap_square s s' r r' k k' hk hk' p a b ha hb e),
    hd', ringedToposCotangentMap_eq_transferMap, Category.assoc]
end HodgeAtoms.Stack.CotangentLocal
