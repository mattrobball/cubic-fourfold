module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback

public noncomputable section

open CategoryTheory Limits Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack CategoricalPullback
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

variable {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (gOver : g ≫ p ≅ pY)

/-- The base-changed action admits comparisons with the first projection, for the zero section and
for every scalar, which respect the maps to the base and the unit, zero, multiplication and
restriction comparisons. -/
@[blueprint "pointed_contracting_a1_action_pullback_first_projection"]
theorem PointedContractingA1Action.existsPullbackFirstProjections :
    ∃ d : (Σ' (_ : (A.pullback g pY gOver).zeroSection ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g ≅
        g ≫ A.zeroSection),
      ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
        (A.pullback g pY gOver).m T s ⋙ ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g).app ⟨op T⟩).toFunctor ≅
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g).app ⟨op T⟩).toFunctor ⋙ A.m T s),
      (∀ (T : Scheme.{u}) (y : Y.toSchPseudofunctor.obj ⟨op T⟩),
        ((q).app ⟨op T⟩).toFunctor.map (((d.1).hom.as.app ⟨op T⟩).toNatTrans.app y) ≫
          (A.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app (((g).app ⟨op T⟩).toFunctor.obj y) =
        ((((A.pullback g pY gOver).zeroSection).app ⟨op T⟩).toFunctor.obj y).iso.hom ≫
          ((g).app ⟨op T⟩).toFunctor.map (((A.pullback g pY gOver).zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app y)) ∧
      (∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : (twoFibreProductStack q g).toSchPseudofunctor.obj ⟨op T⟩),
        ((q).app ⟨op T⟩).toFunctor.map ((d.2 T s).hom.app w) ≫
          scalarOverAt q p A.action A.action_over T s w.fst ≫ w.iso.hom =
        (((A.pullback g pY gOver).m T s).obj w).iso.hom ≫
          ((g).app ⟨op T⟩).toFunctor.map (scalarOverAt (S := S) (X := Y) (Z := (twoFibreProductStack q g)) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY
            (A.pullback g pY gOver).action (A.pullback g pY gOver).action_over T s w)) ∧
      (∀ (T : Scheme.{u}) (w : (twoFibreProductStack q g).toSchPseudofunctor.obj ⟨op T⟩),
        (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g)).app ⟨op T⟩).toFunctor.map (((A.pullback g pY gOver).unitIso T).hom.app w) ≫ (d.2 T 1).hom.app w =
          (A.unitIso T).hom.app w.fst) ∧
      (∀ (T : Scheme.{u}) (w : (twoFibreProductStack q g).toSchPseudofunctor.obj ⟨op T⟩),
        (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g)).app ⟨op T⟩).toFunctor.map (((A.pullback g pY gOver).zeroIso T).hom.app w) ≫
          ((d.1).hom.as.app ⟨op T⟩).toNatTrans.app w.snd =
        (d.2 T 0).hom.app w ≫ (A.zeroIso T).hom.app w.fst ≫
          ((A.zeroSection).app ⟨op T⟩).toFunctor.map w.iso.hom) ∧
      (∀ (T : Scheme.{u}) (s r : Γ(T, ⊤)) (w : (twoFibreProductStack q g).toSchPseudofunctor.obj ⟨op T⟩),
        (d.2 T (s * r)).hom.app w ≫ (A.assocIso T s r).hom.app w.fst =
        (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g)).app ⟨op T⟩).toFunctor.map (((A.pullback g pY gOver).assocIso T s r).hom.app w) ≫
          (d.2 T s).hom.app (((A.pullback g pY gOver).m T r).obj w) ≫ (A.m T s).map ((d.2 T r).hom.app w)) ∧
      (∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤)) (w : (twoFibreProductStack q g).toSchPseudofunctor.obj ⟨op T⟩),
        (scalarActionPullbackAt (S := S) (X := Y) (Z := (twoFibreProductStack q g)) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY
            (A.pullback g pY gOver).action f s ((A.pullback g pY gOver).restrictSection f s) w).fst ≫
          (Z.toSchPseudofunctor.map f.op.toLoc).toFunctor.map ((d.2 T s).hom.app w) =
        (d.2 T' (f.appTop s)).hom.app
            (((twoFibreProductStack q g).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj w) ≫
          scalarActionPullbackAt q p A.action f s (A.restrictSection f s) w.fst) := by
  exact ⟨⟨_, A.pullbackActionProjectionCanonical g pY gOver⟩,
    (A.pullbackCanonicalComparisons g pY gOver).2.2⟩

end HodgeAtoms.Cones
