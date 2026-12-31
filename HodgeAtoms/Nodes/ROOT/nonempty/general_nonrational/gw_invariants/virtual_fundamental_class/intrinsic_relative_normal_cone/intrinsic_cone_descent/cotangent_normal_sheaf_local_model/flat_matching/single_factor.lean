module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.ringedToposSinglePullbackComparisonCompId
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.ringedToposSinglePullbackComparisonTwo

public section
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe w

set_option backward.isDefEq.respectTransparency false in
/-- The single comparison along a factorization is the single comparison
along the original map followed by ordinary transport. -/
theorem chartSingle_factor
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
    (M : SheafOfModules.{w} (ringCatSheaf R)) {N : SheafOfModules.{w} (ringCatSheaf T)}
    (ψ : (modulePullback S T g).obj ((modulePullback R S f).obj M) ⟶ N) :
    (totalPullbackTwoMorphismComparison e).inv.app ((DerivedCategory.singleFunctor _ n).obj M) ≫
      (totalPullbackCompositionComparison f g).hom.app ((DerivedCategory.singleFunctor _ n).obj M) ≫
      (ringedToposTotalLeftPullback S T g).map (ringedToposSinglePullbackComparison f n M) ≫
      ringedToposSinglePullbackComparison g n ((modulePullback R S f).obj M) ≫
      (DerivedCategory.singleFunctor _ n).map ψ =
    ringedToposSinglePullbackComparison p n M ≫
      (DerivedCategory.singleFunctor _ n).map
        ((modulePullbackTwoIso e).inv.app M ≫ (modulePullbackCompIso f g).hom.app M ≫ ψ) := by
  rw [← ringedToposSinglePullbackComparison_comp f g n M ψ]
  apply (cancel_epi ((totalPullbackTwoMorphismComparison e).hom.app
    ((DerivedCategory.singleFunctor _ n).obj M))).mp
  rw [Iso.hom_inv_id_app_assoc, ringedToposSinglePullbackComparison_two,
    Iso.hom_inv_id_app_assoc]

end HodgeAtoms.Stack
