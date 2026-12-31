module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_m
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_zero_lift_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_action_lift_data

@[expose] public noncomputable section

open CategoryTheory Limits Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack CategoricalPullback
open scoped Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.Cones

universe u

set_option quotPrecheck false
local notation "atTest(" f ", " T ")" => ((f).app ⟨op T⟩).toFunctor
local notation "fibre(" X ", " T ")" => (X).toSchPseudofunctor.obj ⟨op T⟩
local notation "restriction(" F ", " f ")" => ((F).map (f).op.toLoc).toFunctor

set_option backward.isDefEq.respectTransparency false in
/-- The base-changed zero map and action map project to the old zero section and the old
action, compatibly with the pullback gluing and with restriction along maps of tests. -/
@[blueprint "pointed_contracting_a1_action_pullback_lift_data"]
theorem PointedContractingA1Action.pullbackLiftData {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (gOver : g ≫ p ≅ pY) :
    let W := twoFibreProductStack q g
    let qY := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g
    let maps := A.pullbackMaps g pY gOver
    let first := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g
    let m := fun (T : Scheme.{u}) (s : Γ(T, ⊤)) =>
      scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙ atTest(maps.2.1, T)
    ∃ (eProj : maps.1.1 ≫ first ≅ g ≫ A.zeroSection)
      (mProj : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
        m T s ⋙ atTest(first, T) ≅ atTest(first, T) ⋙ A.m T s),
    (∀ (T : Scheme.{u}) (y : fibre(Y, T)),
      let e := atTest(maps.1.1, T).obj y
      let η := (eProj.hom.as.app ⟨op T⟩).toNatTrans.app y
      atTest(q, T).map η ≫
        (A.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app (atTest(g, T).obj y) =
      e.iso.hom ≫ atTest(g, T).map ((maps.1.2.hom.as.app ⟨op T⟩).toNatTrans.app y)) ∧
    (∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : fibre(W, T)),
      atTest(q, T).map ((mProj T s).hom.app w) ≫
        scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over T s w.fst ≫ w.iso.hom =
      ((m T s).obj w).iso.hom ≫
        atTest(g, T).map (scalarOverAt (S := S) (X := Y) (Z := W) qY pY maps.2.1 maps.2.2 T s w)) ∧
    (∀ (restrictSection : ∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤)),
        restriction(W.toSchPseudofunctor, f) ⋙
          scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T' (f.appTop s) ≅
        scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙
          restriction(actionDomain Y W qY pY, f)),
      (∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤)) (w : fibre(W, T)),
        ((restrictSection f s).hom.app w).snd = 𝟙 _) →
      ∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤)) (w : fibre(W, T)),
        let w' := ((W.toSchPseudofunctor.map f.op.toLoc).toFunctor).obj w
        (scalarActionPullbackAt (S := S) (X := Y) (Z := W) qY pY maps.2.1 f s
            (restrictSection f s) w).fst ≫
          (Z.toSchPseudofunctor.map f.op.toLoc).toFunctor.map ((mProj T s).hom.app w) =
        (mProj T' (f.appTop s)).hom.app w' ≫
          scalarActionPullbackAt (S := S) (X := X) (Z := Z) q p A.action f s
            (A.restrictSection f s) w.fst) := by
  obtain ⟨eProj, hZero⟩ := A.pullbackZeroLiftData g pY gOver
  obtain ⟨mProj, hAction, hRestriction⟩ := A.pullbackActionLiftData g pY gOver
  refine ⟨eProj, mProj, hZero, hAction, ?_⟩
  intro restrictSection hRestrict T T' f s w
  exact hRestriction restrictSection hRestrict f s w

end HodgeAtoms.Cones
