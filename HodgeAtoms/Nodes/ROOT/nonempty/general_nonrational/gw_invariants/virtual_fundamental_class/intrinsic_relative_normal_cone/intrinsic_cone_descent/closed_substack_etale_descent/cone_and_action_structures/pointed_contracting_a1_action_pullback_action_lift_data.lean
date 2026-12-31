module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_m
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_action_lift_data_canonical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_restriction_comparison_unique

public noncomputable section

open CategoryTheory Limits Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack CategoricalPullback
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

set_option quotPrecheck false
local notation "atTest(" f ", " T ")" => ((f).app ⟨op T⟩).toFunctor
local notation "fibre(" X ", " T ")" => (X).toSchPseudofunctor.obj ⟨op T⟩
local notation "restriction(" F ", " f ")" => ((F).map (f).op.toLoc).toFunctor

set_option backward.isDefEq.respectTransparency false in
/-- The base-changed action projection comparison is compatible with restriction. -/
@[blueprint "pointed_contracting_a1_action_pullback_action_lift_data"]
theorem PointedContractingA1Action.pullbackActionLiftData {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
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
    ∃ (mProj : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
      m T s ⋙ atTest(first, T) ≅ atTest(first, T) ⋙ A.m T s),
      (∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : fibre(W, T)),
        atTest(q, T).map ((mProj T s).hom.app w) ≫
          scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over T s w.fst ≫ w.iso.hom =
        ((m T s).obj w).iso.hom ≫
          atTest(g, T).map (scalarOverAt (S := S) (X := Y) (Z := W) qY pY maps.2.1 maps.2.2 T s w)) ∧
      (∀ (restrictSection : ∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤)),
          restriction(W.toSchPseudofunctor, f) ⋙
            scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T' (f.appTop s) ≅
          scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙
            restriction(actionDomain Y W qY pY, f))
        (hRestrict : ∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤)) (w : fibre(W, T)),
          ((restrictSection f s).hom.app w).snd = 𝟙 _),
        ∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤)) (w : fibre(W, T)),
          let w' := ((W.toSchPseudofunctor.map f.op.toLoc).toFunctor).obj w
          (scalarActionPullbackAt (S := S) (X := Y) (Z := W) qY pY maps.2.1 f s
              (restrictSection f s) w).fst ≫
            (Z.toSchPseudofunctor.map f.op.toLoc).toFunctor.map ((mProj T s).hom.app w) =
          (mProj T' (f.appTop s)).hom.app w' ≫
            scalarActionPullbackAt (S := S) (X := X) (Z := Z) q p A.action f s
              (A.restrictSection f s) w.fst) := by
  intro W qY maps first m
  obtain ⟨hAction, hCanonical⟩ := A.pullbackActionLiftDataCanonicalRestriction g pY gOver
  refine ⟨A.pullbackActionProjectionCanonical g pY gOver, hAction, ?_⟩
  let canonicalRestrictSection : ∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤)),
      restriction(W.toSchPseudofunctor, f) ⋙
          scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T' (f.appTop s) ≅
        scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙
          restriction(actionDomain Y W qY pY, f) :=
    fun {T T'} f s => scalarSectionRestrictionIso (S := S) Y W qY pY f s
  have hCanonicalRestrictSection :
      ∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤))
        (w : fibre(W, T)), ((canonicalRestrictSection f s).hom.app w).snd = 𝟙 _ :=
    fun {T T'} f s w => rfl
  intro restrictSection hRestrict T T' f s w
  have hComparison := scalarSectionRestrictionComparisonHomUnique Y W qY pY f s
    (restrictSection f s) (canonicalRestrictSection f s)
    (hRestrict f s) (hCanonicalRestrictSection f s) w
  simpa [scalarActionPullbackAt, canonicalRestrictSection, hComparison] using
    hCanonical T T' f s w

end HodgeAtoms.Cones
