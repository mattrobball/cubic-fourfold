module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_action_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_m
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.scalar_section_restriction_comparison_public.scalarSectionRestrictionIso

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
local notation "at2(" η ", " T ", " x ")" => ((η).as.app ⟨op T⟩).toNatTrans.app x
set_option hygiene false in
local notation "fst[" f ", " g "]" => TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g
set_option hygiene false in
local notation "snd[" f ", " g "]" => TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g

set_option backward.isDefEq.respectTransparency false in
/-- The comparison of the base-changed multiplication with the old action, from the data of
the three lifts that build it. -/
def PointedContractingA1Action.canonicalProjOfLifts
    {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (gOver : g ≫ p ≅ pY)
    (N : actionDomain Y (twoFibreProductStack q g)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY ⟶
      actionDomain X Z q p)
    (O : actionDomain Y (twoFibreProductStack q g)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY ⟶ a1OfX X p)
    (L : actionDomain Y (twoFibreProductStack q g)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY ⟶ (twoFibreProductStack q g).toSchPseudofunctor)
    (nA : N ≫ fst[snd[HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S), p], q] ≅ O)
    (nB : N ≫ snd[snd[HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S), p], q] ≅
      snd[snd[HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S), pY],
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g] ≫ fst[q, g])
    (oA : O ≫ fst[HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S), p] ≅
      fst[snd[HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S), pY],
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g] ≫
        fst[HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S), pY])
    (oB : O ≫ snd[HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S), p] ≅
      (fst[snd[HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S), pY],
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g] ≫
        snd[HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S), pY]) ≫ g)
    (eA : L ≫ fst[q, g] ≅ N ≫ A.action)
    (eB : L ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g ≅
      snd[snd[HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S), pY],
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g] ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g)
    (hN : ∀ (T : Scheme.{u}) (x : (actionDomain Y (twoFibreProductStack q g)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY).obj ⟨op T⟩),
      (at2(nA.hom, T, x)).snd ≫ at2(oB.hom, T, x) ≫ atTest(g, T).map x.iso.hom ≫
          (atTest(snd[snd[HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S), pY],
            TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g], T).obj x).iso.inv =
        (atTest(N, T).obj x).iso.hom ≫ atTest(q, T).map (at2(nB.hom, T, x))) :
    let first := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g
    let m := fun (T : Scheme.{u}) (s : Γ(T, ⊤)) =>
      scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T s ⋙ atTest(L, T)
    ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
      m T s ⋙ atTest(first, T) ≅ atTest(first, T) ⋙ A.m T s :=
  (PointedContractingA1Action.componentwiseProjOfLifts A g pY gOver N O L nA nB oA oB eA eB hN).2

set_option backward.isDefEq.respectTransparency false in
/-- The action square over X commutes for the componentwise comparison. -/
theorem PointedContractingA1Action.canonicalProjOfLifts_overX
    {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (gOver : g ≫ p ≅ pY)
    (N : actionDomain Y (twoFibreProductStack q g)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY ⟶
      actionDomain X Z q p)
    (O : actionDomain Y (twoFibreProductStack q g)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY ⟶ a1OfX X p)
    (L : actionDomain Y (twoFibreProductStack q g)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY ⟶ (twoFibreProductStack q g).toSchPseudofunctor)
    (nA : N ≫ fst[snd[HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S), p], q] ≅ O)
    (nB : N ≫ snd[snd[HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S), p], q] ≅
      snd[snd[HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S), pY],
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g] ≫ fst[q, g])
    (oA : O ≫ fst[HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S), p] ≅
      fst[snd[HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S), pY],
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g] ≫
        fst[HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S), pY])
    (oB : O ≫ snd[HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S), p] ≅
      (fst[snd[HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S), pY],
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g] ≫
        snd[HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S), pY]) ≫ g)
    (eA : L ≫ fst[q, g] ≅ N ≫ A.action)
    (eB : L ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g ≅
      snd[snd[HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S), pY],
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g] ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g)
    (hA : ∀ (T : Scheme.{u}) (x : (actionDomain Y (twoFibreProductStack q g)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY).obj ⟨op T⟩),
      atTest(q, T).map (at2(eA.hom, T, x)) ≫
          (at2(A.action_over.hom, T, atTest(N, T).obj x) ≫
            atTest(q, T).map (at2(nB.hom, T, x)) ≫
            (atTest(snd[snd[HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S), pY],
              TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g], T).obj x).iso.hom) =
        (atTest(L, T).obj x).iso.hom ≫ atTest(g, T).map (at2(eB.hom, T, x)))
    (hN : ∀ (T : Scheme.{u}) (x : (actionDomain Y (twoFibreProductStack q g)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY).obj ⟨op T⟩),
      (at2(nA.hom, T, x)).snd ≫ at2(oB.hom, T, x) ≫ atTest(g, T).map x.iso.hom ≫
          (atTest(snd[snd[HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S), pY],
            TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g], T).obj x).iso.inv =
        (atTest(N, T).obj x).iso.hom ≫ atTest(q, T).map (at2(nB.hom, T, x))) :
    let first := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g
    let m := fun (T : Scheme.{u}) (s : Γ(T, ⊤)) =>
      scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T s ⋙ atTest(L, T)
    ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : fibre(twoFibreProductStack q g, T)),
      atTest(q, T).map (((PointedContractingA1Action.canonicalProjOfLifts A g pY gOver N O L
        nA nB oA oB eA eB hN) T s).hom.app w) ≫
        scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over T s w.fst ≫ w.iso.hom =
      ((m T s).obj w).iso.hom ≫
        atTest(g, T).map (scalarOverAt (S := S) (X := Y) (Z := twoFibreProductStack q g)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY L eB T s w) := by
  exact A.componentwiseProjOfLifts_overX g pY gOver N O L nA nB oA oB eA eB hA hN

set_option backward.isDefEq.respectTransparency false in
/-- The projection comparison for the base-changed action induced by the canonical
pseudonatural pullback construction, built componentwise from the same lifts as `pullbackMaps`. -/
def PointedContractingA1Action.pullbackActionProjectionCanonical
    {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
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
    ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
      m T s ⋙ atTest(first, T) ≅ atTest(first, T) ⋙ A.m T s := by
  let lifts := A.pullbackActionLifts g pY gOver
  exact A.canonicalProjOfLifts g pY gOver lifts.onDomain lifts.onLine lifts.action
    lifts.domainFst lifts.domainSnd lifts.lineFst lifts.lineSnd lifts.actionFst
    lifts.actionSnd lifts.domain_coherence

set_option backward.isDefEq.respectTransparency false in
/-- The canonical scalar-section restriction comparison is compatible with the
canonical projection comparison from the pseudonatural pullback construction. -/
@[blueprint "pointed_contracting_a1_action_pullback_action_lift_data_canonical"]
theorem PointedContractingA1Action.pullbackActionLiftDataCanonicalRestriction
    {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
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
    let mProj := A.pullbackActionProjectionCanonical g pY gOver
    (∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : fibre(W, T)),
      atTest(q, T).map ((mProj T s).hom.app w) ≫
        scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over T s w.fst ≫ w.iso.hom =
      ((m T s).obj w).iso.hom ≫
        atTest(g, T).map (scalarOverAt (S := S) (X := Y) (Z := W) qY pY maps.2.1 maps.2.2 T s w)) ∧
    let restrictSection : ∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤)),
        restriction(W.toSchPseudofunctor, f) ⋙
            scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T' (f.appTop s) ≅
          scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙
            restriction(actionDomain Y W qY pY, f) :=
      fun {T T'} f s =>
        scalarSectionRestrictionIso (S := S) Y W qY pY f s
    ∀ (T T' : Scheme.{u}) (f : T' ⟶ T) (s : Γ(T, ⊤)) (w : fibre(W, T)),
      let w' := ((W.toSchPseudofunctor.map f.op.toLoc).toFunctor).obj w
      (scalarActionPullbackAt (S := S) (X := Y) (Z := W) qY pY maps.2.1 f s
          (restrictSection f s) w).fst ≫
        (Z.toSchPseudofunctor.map f.op.toLoc).toFunctor.map ((mProj T s).hom.app w) =
      (mProj T' (f.appTop s)).hom.app w' ≫
        scalarActionPullbackAt (S := S) (X := X) (Z := Z) q p A.action f s
          (A.restrictSection f s) w.fst := by
  let lifts := A.pullbackActionLifts g pY gOver
  refine ⟨?_, ?_⟩
  · exact A.canonicalProjOfLifts_overX g pY gOver lifts.onDomain lifts.onLine lifts.action
      lifts.domainFst lifts.domainSnd lifts.lineFst lifts.lineSnd lifts.actionFst
      lifts.actionSnd lifts.action_coherence lifts.domain_coherence
  · intro _r T T' f s w w'
    exact A.componentwiseProjOfLifts_restrict g pY gOver lifts.onDomain lifts.onLine
      lifts.action lifts.domainFst lifts.domainSnd lifts.lineFst lifts.lineSnd
      lifts.actionFst lifts.actionSnd lifts.domain_coherence
      (fun {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤)) =>
        scalarSectionRestrictionIso (S := S) Y (twoFibreProductStack q g)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY f s)
      (fun f s w => rfl) (fun f s w => rfl) f s w

end HodgeAtoms.Cones
