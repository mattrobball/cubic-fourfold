module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.single_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison.api

public section
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe w

set_option backward.isDefEq.respectTransparency false in
/-- A projection through a factorized pullback is computed by composing
the two ordinary maps on the chosen augmentations. -/
theorem chartProjection_factor
    {C D B : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} B]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
    (f : Sheaf.RingedToposMorphism R S) (g : Sheaf.RingedToposMorphism S T)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
    [(Sheaf.modulePullback R S f).Additive]
    [Functor.HasLeftDerivedFunctor
      ((Sheaf.modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(Sheaf.modulePullback S T g).Additive]
    [Functor.HasLeftDerivedFunctor
      ((Sheaf.modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(Sheaf.modulePullback R T (Sheaf.RingedToposMorphism.comp f g)).Additive]
    [Functor.HasLeftDerivedFunctor
      ((Sheaf.modulePullback R T (Sheaf.RingedToposMorphism.comp f g)).mapHomotopyCategory
          (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    (p : RingedToposMorphism R T)
    [(modulePullback R T p).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R T p).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    (e : RingedToposMorphism.Iso (f.comp g) p) (n : ℤ)
    {X : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))}
    {Y : DerivedCategory (SheafOfModules.{w} (ringCatSheaf S))}
    {M : SheafOfModules.{w} (ringCatSheaf R)}
    {N : SheafOfModules.{w} (ringCatSheaf S)}
    {G : SheafOfModules.{w} (ringCatSheaf T)}
    (a : X ⟶ (DerivedCategory.singleFunctor _ n).obj M)
    (b : Y ⟶ (DerivedCategory.singleFunctor _ n).obj N)
    (k : (ringedToposTotalLeftPullback R S f).obj X ⟶ Y)
    (E : (modulePullback R S f).obj M ⟶ N)
    (t : (modulePullback S T g).obj N ⟶ G)
    (v : (ringedToposTotalLeftPullback S T g).obj Y ⟶ (DerivedCategory.singleFunctor _ n).obj G)
    (hE : (ringedToposTotalLeftPullback R S f).map a ≫
        ringedToposSinglePullbackComparison f n M ≫ (DerivedCategory.singleFunctor _ n).map E =
      k ≫ b)
    (ht : (ringedToposTotalLeftPullback S T g).map b ≫
        ringedToposSinglePullbackComparison g n N ≫ (DerivedCategory.singleFunctor _ n).map t = v) :
    (totalPullbackTwoMorphismComparison e).inv.app X ≫
      (totalPullbackCompositionComparison f g).hom.app X ≫
      (ringedToposTotalLeftPullback S T g).map k ≫ v =
    (ringedToposTotalLeftPullback R T p).map a ≫ ringedToposSinglePullbackComparison p n M ≫
      (DerivedCategory.singleFunctor _ n).map
        ((modulePullbackTwoIso e).inv.app M ≫ (modulePullbackCompIso f g).hom.app M ≫
          (modulePullback S T g).map E ≫ t) := by
  let D := ringedToposTotalLeftPullback S T g
  let u := (totalPullbackTwoMorphismComparison e).symm ≪≫ totalPullbackCompositionComparison f g
  have hn : u.hom.app X ≫ D.map ((ringedToposTotalLeftPullback R S f).map a) =
      (ringedToposTotalLeftPullback R T p).map a ≫ u.hom.app _ := (u.hom.naturality a).symm
  simp only [u, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc] at hn
  rw [← ht, ← Category.assoc (D.map k), ← D.map_comp, ← hE,
    D.map_comp, D.map_comp, Category.assoc, Category.assoc,
    ← Category.assoc (D.map ((DerivedCategory.singleFunctor _ n).map E)),
    ringedToposSinglePullbackComparison_naturality, Category.assoc,
    ← Functor.map_comp, ← chartSingle_factor f g p e n M ((modulePullback S T g).map E ≫ t)]
  simp only [← Category.assoc]
  simp only [← Category.assoc] at hn
  rw [hn]
end HodgeAtoms.Stack
