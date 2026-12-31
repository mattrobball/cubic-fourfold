module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.single_adjunct

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures

public section
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe u

/-- After a compatible conormal projection, the intrinsic class is the negative
pullback of the connecting map with coefficients changed by adjunction. -/
theorem traceKernel_projected_boundary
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
    {X : DerivedCategory (SheafOfModules.{u+1} (ringCatSheaf B))}
    (x : X ⟶ (DerivedCategory.singleFunctor _ (-1)).obj L)
    (δ : X ⟶ ((DerivedCategory.singleFunctor _ 0).obj N)⟦(1 : ℤ)⟧)
    (hx : x ≫ (DerivedCategory.singleFunctor _ (-1)).map θ ≫
      ((DerivedCategory.singleFunctors _).shiftIso (1 : ℤ) (-1) 0 (by decide)).inv.app N = -δ) :
    let P := ringedToposTotalLeftPullback B R f
    ∀ (y : P.obj X ⟶ (DerivedCategory.singleFunctor _ (-1)).obj L'),
      y = P.map x ≫ ringedToposSinglePullbackComparison f (-1) L ≫
        (DerivedCategory.singleFunctor _ (-1)).map c →
      y ≫ (DerivedCategory.singleFunctor _ (-1)).map θ' =
        -(P.map (δ ≫ ((DerivedCategory.singleFunctors _).shiftIso
          (1 : ℤ) (-1) 0 (by decide)).hom.app N) ≫
          ringedToposSinglePullbackComparison f (-1) N ≫
          (DerivedCategory.singleFunctor _ (-1)).map
            (((modulePullbackDirectImageAdjunction B R f).homEquiv _ M).symm w)) := by
  intro P y hy
  obtain ⟨s, h⟩ := (ringedToposTotalLeftPullback_structures B R f).1
  letI : P.CommShift ℤ := s
  letI : P.IsTriangulated := h
  letI : P.Additive := Functor.IsTriangulated.instAdditive P
  let e := ((DerivedCategory.singleFunctors (SheafOfModules.{u+1} (ringCatSheaf B))).shiftIso
    (1 : ℤ) (-1) 0 (by decide)).app N
  have he : x ≫ (DerivedCategory.singleFunctor _ (-1)).map θ = (-δ) ≫ e.hom := by
    rw [← hx, Category.assoc, Category.assoc]
    change _ = x ≫ _ ≫ e.inv ≫ e.hom
    rw [e.inv_hom_id, Category.comp_id]
  rw [hy, Category.assoc, Category.assoc, traceKernel_single_adjunct f θ θ' c w ha,
    ← Category.assoc, ← Functor.map_comp, he, Preadditive.neg_comp, Functor.map_neg,
    Preadditive.neg_comp]
  <;> rfl

end HodgeAtoms.Stack
