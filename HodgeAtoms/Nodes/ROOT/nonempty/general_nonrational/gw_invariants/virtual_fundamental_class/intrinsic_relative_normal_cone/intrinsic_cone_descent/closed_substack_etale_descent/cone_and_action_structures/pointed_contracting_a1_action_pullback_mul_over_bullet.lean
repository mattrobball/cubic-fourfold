module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_m

@[expose] public noncomputable section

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

/-- The multiplication comparison for the pulled-back action is over Y. -/
@[blueprint "pointed_contracting_a1_action_pullback_mul_over_bullet"]
theorem pullbackMulOverBullet
    {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (gOver : g ≫ p ≅ pY)
    (aY : actionDomain Y (twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY ⟶
      (twoFibreProductStack q g).toSchPseudofunctor)
    (aYOver : aY ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) pY)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) ≫
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) :
    (component : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre((twoFibreProductStack q g), T)),
        ((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T (s * t) ⋙ atTest(aY, T))).obj w ≅ (((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T t ⋙ atTest(aY, T))) ⋙ ((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T s ⋙ atTest(aY, T)))).obj w) →
    (hCompOver : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (z : fibre((twoFibreProductStack q g), T)),
      atTest((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g), T).map ((component T s t z).hom) ≫
        scalarOverAt (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY aY aYOver T s (((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T t ⋙ atTest(aY, T))).obj z) ≫ scalarOverAt (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY aY aYOver T t z = scalarOverAt (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY aY aYOver T (s * t) z) →
    (assocIso : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)),
        (scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T (s * t) ⋙ atTest(aY, T)) ≅ (scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T t ⋙ atTest(aY, T)) ⋙ (scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T s ⋙ atTest(aY, T))) →
    (hApp : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre((twoFibreProductStack q g), T)),
      (assocIso T s t).hom.app w = (component T s t w).hom) →
    coherentMulOver Y (twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY aY aYOver assocIso := by
  intro component hCompOver assocIso hApp T s t z
  rw [hApp T s t z]
  exact hCompOver T s t z

end HodgeAtoms.Cones
