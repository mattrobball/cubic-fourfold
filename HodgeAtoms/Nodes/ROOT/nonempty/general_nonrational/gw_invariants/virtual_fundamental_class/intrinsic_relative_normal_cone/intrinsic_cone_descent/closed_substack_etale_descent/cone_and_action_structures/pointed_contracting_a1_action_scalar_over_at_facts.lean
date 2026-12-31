module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_m

public noncomputable section

open CategoryTheory Limits Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack CategoricalPullback
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

set_option quotPrecheck false
local notation "atTest(" f ", " T ")" => ((f).app ⟨op T⟩).toFunctor
local notation "fibre(" X ", " T ")" => (X).toSchPseudofunctor.obj ⟨op T⟩
set_option hygiene false in
local notation "over(" T ", " s ", " w ")" =>
  scalarOverAt (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY aY aYOver T s w

set_option backward.isDefEq.respectTransparency false in
/-- Transport of a scalar equality through the over-Y comparison for the pulled-back action. -/
theorem pullbackUnitInnerBulletEqOver
    {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (aY : actionDomain Y (twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY ⟶
      (twoFibreProductStack q g).toSchPseudofunctor)
    (aYOver : aY ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) pY)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) ≫
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) :
    ∀ (T : Scheme.{u}) {c₁ c₂ : Γ(T, ⊤)} (h : c₁ = c₂)
      (w : fibre((twoFibreProductStack q g), T)),
      atTest((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g), T).map
          (eqToHom (congrArg (fun c => ((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T c ⋙ atTest(aY, T))).obj w) h)) ≫
            over(T, c₂, w) =
        over(T, c₁, w) := by
  intro T c₁ c₂ h w
  subst h
  simp

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the pulled-back over-Y comparison at a variable morphism. -/
theorem pullbackUnitInnerBulletOverRaw
    {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (aY : actionDomain Y (twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY ⟶
      (twoFibreProductStack q g).toSchPseudofunctor)
    (aYOver : aY ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) pY)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) ≫
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) :
    ∀ (T : Scheme.{u}) (s : Γ(T, ⊤))
      {a b : fibre((twoFibreProductStack q g), T)} (ψ : a ⟶ b),
      atTest((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g), T).map
          (((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T s ⋙ atTest(aY, T))).map ψ) ≫
            over(T, s, b) =
        over(T, s, a) ≫
          atTest((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g), T).map ψ := by
  intro T s a b ψ
  simpa [over, scalarOverAt, TauCeti.Stack.twoFiberProduct.snd, scalarSectionOnTest,
    CategoricalPullback.π₂_map] using
    (aYOver.hom.as.app ⟨op T⟩).toNatTrans.naturality
      ((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T s).map ψ)

set_option backward.isDefEq.respectTransparency false in
/-- The pulled-back over-Y comparisons are isomorphisms. -/
theorem pullbackUnitInnerBulletIsoOver
    {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (aY : actionDomain Y (twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY ⟶
      (twoFibreProductStack q g).toSchPseudofunctor)
    (aYOver : aY ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) pY)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) ≫
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) :
    ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : fibre((twoFibreProductStack q g), T)),
      IsIso (over(T, s, w)) := by
  intro T s w
  exact ⟨(aYOver.inv.as.app ⟨op T⟩).toNatTrans.app
      ((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T s).obj w),
    congrArg (fun t => (t.as.app ⟨op T⟩).toNatTrans.app
      ((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T s).obj w))
      aYOver.hom_inv_id,
    congrArg (fun t => (t.as.app ⟨op T⟩).toNatTrans.app
      ((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T s).obj w))
      aYOver.inv_hom_id⟩

end HodgeAtoms.Cones
