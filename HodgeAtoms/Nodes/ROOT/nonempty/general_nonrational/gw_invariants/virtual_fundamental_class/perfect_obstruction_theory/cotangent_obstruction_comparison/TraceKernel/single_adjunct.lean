module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1

public section
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe u

/-- Transport an adjunction square to the derived pullback of single modules. -/
theorem traceKernel_single_adjunct
    {C : Type (u+1)} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {B R : Sheaf J CommRingCat.{u+1}}
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf B))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf R))]
    (f : RingedToposMorphism B R)
    {L N : SheafOfModules.{u+1} (ringCatSheaf B)}
    {L' M : SheafOfModules.{u+1} (ringCatSheaf R)}
    (θ : L ⟶ N) (θ' : L' ⟶ M) (c : (modulePullback B R f).obj L ⟶ L')
    (w : N ⟶ (moduleDirectImage f).obj M)
    (ha : (modulePullbackDirectImageAdjunction B R f).homEquiv _ _ (c ≫ θ') = θ ≫ w)
    (n : ℤ) :
          ringedToposSinglePullbackComparison f n _ ≫
            (DerivedCategory.singleFunctor _ n).map c ≫
            (DerivedCategory.singleFunctor _ n).map θ' =
          (ringedToposTotalLeftPullback B R f).map
            ((DerivedCategory.singleFunctor _ n).map θ) ≫
            ringedToposSinglePullbackComparison f n _ ≫
              (DerivedCategory.singleFunctor _ n).map
                (((modulePullbackDirectImageAdjunction B R f).homEquiv _ M).symm w) := by
  let adj := modulePullbackDirectImageAdjunction B R f
  have hm : c ≫ θ' = (modulePullback B R f).map θ ≫ (adj.homEquiv _ M).symm w := by
    exact ((adj.homEquiv L M).eq_symm_apply.mpr ha).trans
      (adj.homEquiv_naturality_left_symm θ w)
  rw [← Functor.map_comp, hm, Functor.map_comp, ← Category.assoc,
    ← ringedToposSinglePullbackComparison_naturality, Category.assoc]

end HodgeAtoms.Stack
