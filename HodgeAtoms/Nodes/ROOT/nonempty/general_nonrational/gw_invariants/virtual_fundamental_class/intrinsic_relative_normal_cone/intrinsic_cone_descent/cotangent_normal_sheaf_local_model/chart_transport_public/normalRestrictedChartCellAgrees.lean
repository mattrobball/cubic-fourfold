module

public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_pullback_zero_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.equivariant_cone_chart_restriction_public.pointedPullbackScalarProjection

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack













/-- The two chart paths agree in the further pullback of the normal stack,
including the zero and scalar comparisons of the canonical pullback base-change map. -/
def normalRestrictedChartCellAgrees
    {S U₀ U₁ : Scheme.{u}} {X N Q₀ Q₁ : StackInGroupoids.{u}}
    {π : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {pX : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (action : HodgeAtoms.Cones.PointedContractingA1Action X N π pX)
    (u₀ : (schemeStack U₀).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (u₁ : (schemeStack U₁).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (p₀ : (schemeStack U₀).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (p₁ : (schemeStack U₁).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (baseOver₀ : u₀ ≫ pX ≅ p₀) (baseOver₁ : u₁ ≫ pX ≅ p₁)
    (h : (schemeStack U₀).toSchPseudofunctor ⟶ (schemeStack U₁).toSchPseudofunctor)
    (overX : u₀ ≅ h ≫ u₁) (g : Q₀.toSchPseudofunctor ⟶ Q₁.toSchPseudofunctor)
    {α₀ direct lower : Q₀.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} π u₀}
    {α₁ upper : Q₁.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} π u₁}
    (βDirect : direct ≅ α₀) (βLower : lower ≅ α₀) (βUpper : upper ≅ α₁)
    (directFst : direct ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π u₀ ≅
      g ≫ (upper ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π u₁))
    (lowerFst : lower ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π u₀ ≅
      g ≫ (α₁ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π u₁)) : Prop :=
  let fst₀ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π u₀
  let fst₁ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π u₁
  let snd₀ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π u₀
  let snd₁ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π u₁
  let pull₀ := action.pullback u₀ p₀ baseOver₀
  let pull₁ := action.pullback u₁ p₁ baseOver₁
  let zero₀ := action.pullbackZeroProjection u₀ p₀ baseOver₀
  let zero₁ := action.pullbackZeroProjection u₁ p₁ baseOver₁
  let scalar₀ := pointedPullbackScalarProjection action u₀ p₀ baseOver₀
  let scalar₁ := pointedPullbackScalarProjection action u₁ p₁ baseOver₁
  ∃ (baseChange : TauCeti.Stack.twoFiberProduct.{u + 1, u} π u₀ ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} π u₁)
    (baseFst : baseChange ≫ fst₁ ≅ fst₀) (baseSnd : baseChange ≫ snd₁ ≅ snd₀ ≫ h)
    (baseZero : pull₀.zeroSection ≫ baseChange ≅ h ≫ pull₁.zeroSection)
    (baseScalar : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
      pull₀.m T s ⋙ (baseChange.app ⟨op T⟩).toFunctor ≅
        (baseChange.app ⟨op T⟩).toFunctor ⋙ pull₁.m T s)
    (directChange : direct ≫ baseChange ≅ g ≫ upper)
    (lowerChange : lower ≫ baseChange ≅ g ≫ α₁),
    (whiskerRightIso baseFst π ≪≫ twoFibreProductComm.{u, u + 1} π u₀ ≪≫
        whiskerLeftIso snd₀ overX ≪≫ (associator snd₀ h u₁).symm =
      associator baseChange fst₁ π ≪≫
        whiskerLeftIso baseChange (twoFibreProductComm.{u, u + 1} π u₁) ≪≫
        (associator baseChange snd₁ u₁).symm ≪≫ whiskerRightIso baseSnd u₁) ∧
    (associator pull₀.zeroSection baseChange fst₁ ≪≫
        whiskerLeftIso pull₀.zeroSection baseFst ≪≫ zero₀ =
      whiskerRightIso baseZero fst₁ ≪≫ associator h pull₁.zeroSection fst₁ ≪≫
        whiskerLeftIso h zero₁ ≪≫ (associator h u₁ action.zeroSection).symm ≪≫
        whiskerRightIso overX.symm action.zeroSection) ∧
    (∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (z : (TauCeti.Stack.twoFiberProduct.{u + 1, u} π u₀).obj ⟨op T⟩),
      let C := (Pseudofunctor.StrongTrans.isoApp baseFst ⟨op T⟩).hom.toNatTrans
      let bT := (baseChange.app ⟨op T⟩).toFunctor
      let f₁ := (fst₁.app ⟨op T⟩).toFunctor
      f₁.map ((baseScalar T s).hom.app z) ≫
          (scalar₁ T s).hom.app (bT.obj z) ≫ (action.m T s).map (C.app z) =
        C.app ((pull₀.m T s).obj z) ≫ (scalar₀ T s).hom.app z) ∧
    (whiskerRightIso directChange fst₁ =
      associator direct baseChange fst₁ ≪≫ whiskerLeftIso direct baseFst ≪≫ directFst ≪≫
        (associator g upper fst₁).symm) ∧
    (whiskerRightIso lowerChange fst₁ =
      associator lower baseChange fst₁ ≪≫ whiskerLeftIso lower baseFst ≪≫ lowerFst ≪≫
        (associator g α₁ fst₁).symm) ∧
    whiskerRightIso βDirect baseChange =
      directChange ≪≫ whiskerLeftIso g βUpper ≪≫ lowerChange.symm ≪≫
        whiskerRightIso βLower baseChange


end HodgeAtoms.Stack
