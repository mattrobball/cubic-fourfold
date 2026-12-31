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
local notation "at2(" η ", " T ", " x ")" => ((η).as.app ⟨op T⟩).toNatTrans.app x
local notation "restriction(" F ", " f ")" => ((F).map (f).op.toLoc).toFunctor
set_option hygiene false in
local notation "fst[" f ", " g "]" => TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g
set_option hygiene false in
local notation "snd[" f ", " g "]" => TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g

set_option hygiene false in
local notation "LINE" => HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)
set_option hygiene false in
local notation "QY" => TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g
set_option hygiene false in
local notation "WW" => twoFibreProductStack q g
set_option hygiene false in
local notation "DOM" => actionDomain Y (twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY

set_option backward.isDefEq.respectTransparency false in
/-- The componentwise construction: the pullback comparison and the projection comparison,
from the data of the three lifts that build it. -/
def PointedContractingA1Action.componentwiseProjOfLifts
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
    (_eB : L ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g ≅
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
    (∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w0 : fibre(twoFibreProductStack q g, T)),
        atTest(N, T).obj ((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T s).obj w0) ≅
        (scalarSectionOnTest (S := S) (X := X) (Z := Z) q p T s).obj w0.fst) ×
      ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
        m T s ⋙ atTest(first, T) ≅ atTest(first, T) ⋙ A.m T s := by
  intro first m
  let W := twoFibreProductStack q g
  let qY := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g
  let line := HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)
  let ptIso : ∀ {K F : SchPseudofunctor.{u}} {a b : K ⟶ F} (e : a ≅ b) (T : Scheme.{u})
      (x : K.obj ⟨op T⟩), atTest(a, T).obj x ≅ atTest(b, T).obj x :=
    fun e T x =>
      { hom := at2(e.hom, T, x)
        inv := at2(e.inv, T, x)
        hom_inv_id := by
          exact congrArg (fun t => (t.as.app ⟨op T⟩).toNatTrans.app x) e.hom_inv_id
        inv_hom_id := by
          exact congrArg (fun t => (t.as.app ⟨op T⟩).toNatTrans.app x) e.inv_hom_id }
  let σW := fun (T : Scheme.{u}) (s : Γ(T, ⊤)) =>
    scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s
  let σZ := fun (T : Scheme.{u}) (s : Γ(T, ⊤)) =>
    scalarSectionOnTest (S := S) (X := X) (Z := Z) q p T s
  let ψ : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w0 : fibre(W, T)),
      atTest(O, T).obj ((σW T s).obj w0) ≅ ((σZ T s).obj w0.fst).fst :=
    fun T s w0 => CategoricalPullback.mkIso
      (eqToIso (by
        have e1 := at2(oA.hom, T, (σW T s).obj w0)
        have e2 := (gOver.hom.as.app ⟨op T⟩).toNatTrans.app w0.snd
        have e3 := atTest(p, T).map w0.iso.hom
        have h1 := ULift.ext (Discrete.ext (Discrete.eq_of_hom e1))
        exact h1.trans (congrArg (discreteCat.{u, u + 1}.map (↾fun t : T ⟶ S =>
          AffineSpace.homOfVector t (fun _ : PUnit.{u + 1} => s))).toFunctor.obj
            (ULift.ext (Discrete.ext (Discrete.eq_of_hom (e3 ≫ e2))))).symm))
      (ptIso oB T ((σW T s).obj w0) ≪≫ w0.iso.symm)
      (by exact Discrete.hom_eq)
  let φ : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w0 : fibre(W, T)),
      atTest(N, T).obj ((σW T s).obj w0) ≅ (σZ T s).obj w0.fst :=
    fun T s w0 => CategoricalPullback.mkIso
      (ptIso nA T ((σW T s).obj w0) ≪≫ ψ T s w0)
      (ptIso nB T ((σW T s).obj w0))
      (by
        have h := hN T ((σW T s).obj w0)
        rw [← h]
        simp [TauCeti.Stack.twoFiberProduct.snd]
        have e1 : ((σZ T s).obj w0.fst).iso.hom = 𝟙 _ := rfl
        have e2 : ((σW T s).obj w0).iso.hom = 𝟙 _ := rfl
        rw [e1, e2]
        erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
        rfl)
  refine ⟨φ, fun T s => NatIso.ofComponents
      (fun w0 => ptIso eA T ((σW T s).obj w0) ≪≫
        atTest(A.action, T).mapIso (φ T s w0)) ?_⟩
  · intro w0 w1 f
    have natA := (eA.hom.as.app ⟨op T⟩).toNatTrans.naturality
      ((σW T s).map f)
    have key : atTest(N, T).map ((σW T s).map f) ≫ (φ T s w1).hom =
        (φ T s w0).hom ≫ (σZ T s).map f.fst := by
      have natNA := (nA.hom.as.app ⟨op T⟩).toNatTrans.naturality
        ((σW T s).map f)
      have natNB := (nB.hom.as.app ⟨op T⟩).toNatTrans.naturality
        ((σW T s).map f)
      have natOB := (oB.hom.as.app ⟨op T⟩).toNatTrans.naturality
        ((σW T s).map f)
      have fw := CategoricalPullback.Hom.w' f
      have natNA' := congrArg CategoricalPullback.Hom.snd natNA
      apply CategoricalPullback.hom_ext
      · apply CategoricalPullback.hom_ext
        · exact Discrete.hom_eq
        · have nA2 : (atTest(N ≫ fst[snd[line, p], q], T).map
                ((σW T s).map f)).snd ≫
                (at2(nA.hom, T, (σW T s).obj w1)).snd =
              (at2(nA.hom, T, (σW T s).obj w0)).snd ≫
                (atTest(O, T).map ((σW T s).map f)).snd := natNA'
          have oB2 : (atTest(O, T).map ((σW T s).map f)).snd ≫
                at2(oB.hom, T, (σW T s).obj w1) =
              at2(oB.hom, T, (σW T s).obj w0) ≫
                atTest(g, T).map f.snd := natOB
          have fw2 : atTest(g, T).map f.snd ≫ w1.iso.inv = w0.iso.inv ≫ atTest(q, T).map f.fst :=
            fw
          change (atTest(N ≫ fst[snd[line, p], q], T).map ((σW T s).map f)).snd ≫
              (at2(nA.hom, T, (σW T s).obj w1)).snd ≫
              at2(oB.hom, T, (σW T s).obj w1) ≫ w1.iso.inv =
            ((at2(nA.hom, T, (σW T s).obj w0)).snd ≫
              at2(oB.hom, T, (σW T s).obj w0) ≫ w0.iso.inv) ≫
              atTest(q, T).map f.fst
          rw [reassoc_of% nA2, reassoc_of% oB2, fw2]
          simp only [Category.assoc]
      · exact natNB
    have hA2 : atTest(L ≫ fst[q, g], T).map ((σW T s).map f) ≫
          at2(eA.hom, T, (σW T s).obj w1) =
        at2(eA.hom, T, (σW T s).obj w0) ≫
          atTest(A.action, T).map (atTest(N, T).map ((σW T s).map f)) := natA
    change atTest(L ≫ fst[q, g], T).map ((σW T s).map f) ≫
        at2(eA.hom, T, (σW T s).obj w1) ≫
          atTest(A.action, T).map (φ T s w1).hom =
      (at2(eA.hom, T, (σW T s).obj w0) ≫
        atTest(A.action, T).map (φ T s w0).hom) ≫ atTest(A.action, T).map ((σZ T s).map f.fst)
    rw [reassoc_of% hA2, ← CategoryTheory.Functor.map_comp, key, CategoryTheory.Functor.map_comp,
      Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The componentwise scalar comparison commutes with projection to the old base. -/
theorem PointedContractingA1Action.componentwiseProjOfLifts_overX
    {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (gOver : g ≫ p ≅ pY)
    (N : DOM ⟶ actionDomain X Z q p) (O : DOM ⟶ a1OfX X p)
    (L : DOM ⟶ (twoFibreProductStack q g).toSchPseudofunctor)
    (nA : N ≫ fst[snd[LINE, p], q] ≅ O)
    (nB : N ≫ snd[snd[LINE, p], q] ≅ snd[snd[LINE, pY], QY] ≫ fst[q, g])
    (oA : O ≫ fst[LINE, p] ≅ fst[snd[LINE, pY], QY] ≫ fst[LINE, pY])
    (oB : O ≫ snd[LINE, p] ≅ (fst[snd[LINE, pY], QY] ≫ snd[LINE, pY]) ≫ g)
    (eA : L ≫ fst[q, g] ≅ N ≫ A.action)
    (eB : L ≫ QY ≅ snd[snd[LINE, pY], QY] ≫ QY)
    (hA : ∀ (T : Scheme.{u}) (x : (DOM).obj ⟨op T⟩),
      atTest(q, T).map (at2(eA.hom, T, x)) ≫
          (at2(A.action_over.hom, T, atTest(N, T).obj x) ≫
            atTest(q, T).map (at2(nB.hom, T, x)) ≫
            (atTest(snd[snd[LINE, pY], QY], T).obj x).iso.hom) =
        (atTest(L, T).obj x).iso.hom ≫ atTest(g, T).map (at2(eB.hom, T, x)))
    (hN : ∀ (T : Scheme.{u}) (x : (DOM).obj ⟨op T⟩),
      (at2(nA.hom, T, x)).snd ≫ at2(oB.hom, T, x) ≫ atTest(g, T).map x.iso.hom ≫
          (atTest(snd[snd[LINE, pY], QY], T).obj x).iso.inv =
        (atTest(N, T).obj x).iso.hom ≫ atTest(q, T).map (at2(nB.hom, T, x))) :
    let m := fun (T : Scheme.{u}) (s : Γ(T, ⊤)) =>
      scalarSectionOnTest (S := S) (X := Y) (Z := WW) QY pY T s ⋙ atTest(L, T)
    let mProj := (A.componentwiseProjOfLifts g pY gOver N O L nA nB oA oB eA eB hN).2
    ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : fibre(WW, T)),
      atTest(q, T).map ((mProj T s).hom.app w) ≫
        scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over T s w.fst ≫ w.iso.hom =
      ((m T s).obj w).iso.hom ≫
        atTest(g, T).map (scalarOverAt (S := S) (X := Y) (Z := WW) QY pY L eB T s w) := by
  dsimp only
  intro T s w0
  let x := (scalarSectionOnTest (S := S) (X := Y) (Z := WW) QY pY T s).obj w0
  have nat := (A.action_over.hom.as.app ⟨op T⟩).toNatTrans.naturality
    ((PointedContractingA1Action.componentwiseProjOfLifts A g pY gOver N O L nA nB oA oB eA eB hN).1 T s w0).hom
  have key := hA T x
  change atTest(q, T).map (at2(eA.hom, T, x) ≫
      atTest(A.action, T).map ((PointedContractingA1Action.componentwiseProjOfLifts A g pY gOver N O L nA nB oA oB eA eB hN).1 T s w0).hom) ≫
      at2(A.action_over.hom, T, (scalarSectionOnTest (S := S) (X := X) (Z := Z) q p T s).obj w0.fst) ≫ w0.iso.hom =
    (atTest(L, T).obj x).iso.hom ≫
      atTest(g, T).map (at2(eB.hom, T, x))
  rw [Functor.map_comp, Category.assoc]
  erw [reassoc_of% nat]
  exact key

set_option backward.isDefEq.respectTransparency false in
/-- The componentwise projection comparison is compatible with restriction along a map
of test schemes, for a scalar-section restriction comparison on `W` whose `W`-coordinate
(`.snd`) and whose `Y`-component of the affine-line-over-`Y` component (`.fst.snd`) are
both identities. -/
theorem PointedContractingA1Action.componentwiseProjOfLifts_restrict
    {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (gOver : g ≫ p ≅ pY)
    (N : DOM ⟶ actionDomain X Z q p) (O : DOM ⟶ a1OfX X p)
    (L : DOM ⟶ (twoFibreProductStack q g).toSchPseudofunctor)
    (nA : N ≫ fst[snd[LINE, p], q] ≅ O)
    (nB : N ≫ snd[snd[LINE, p], q] ≅ snd[snd[LINE, pY], QY] ≫ fst[q, g])
    (oA : O ≫ fst[LINE, p] ≅ fst[snd[LINE, pY], QY] ≫ fst[LINE, pY])
    (oB : O ≫ snd[LINE, p] ≅ (fst[snd[LINE, pY], QY] ≫ snd[LINE, pY]) ≫ g)
    (eA : L ≫ fst[q, g] ≅ N ≫ A.action)
    (eB : L ≫ QY ≅ snd[snd[LINE, pY], QY] ≫ QY)
    (hN : ∀ (T : Scheme.{u}) (x : (DOM).obj ⟨op T⟩),
      (at2(nA.hom, T, x)).snd ≫ at2(oB.hom, T, x) ≫ atTest(g, T).map x.iso.hom ≫
          (atTest(snd[snd[LINE, pY], QY], T).obj x).iso.inv =
        (atTest(N, T).obj x).iso.hom ≫ atTest(q, T).map (at2(nB.hom, T, x)))
    (restrictSectionW : ∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤)),
      restriction((twoFibreProductStack q g).toSchPseudofunctor, f) ⋙
          scalarSectionOnTest (S := S) (X := Y) (Z := WW) QY pY T' (f.appTop s) ≅
        scalarSectionOnTest (S := S) (X := Y) (Z := WW) QY pY T s ⋙ restriction(DOM, f))
    (hRWsnd : ∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤)) (w : fibre(WW, T)),
      ((restrictSectionW f s).hom.app w).snd = 𝟙 _)
    (hRWfstSnd : ∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤)) (w : fibre(WW, T)),
      ((restrictSectionW f s).hom.app w).fst.snd = 𝟙 _) :
    let mProj := (A.componentwiseProjOfLifts g pY gOver N O L nA nB oA oB eA eB hN).2
    ∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤)) (w : fibre(WW, T)),
      (scalarActionPullbackAt (S := S) (X := Y) (Z := WW) QY pY L f s
          (restrictSectionW f s) w).fst ≫
        restriction(Z.toSchPseudofunctor, f).map ((mProj T s).hom.app w) =
      (mProj T' (f.appTop s)).hom.app (restriction((twoFibreProductStack q g).toSchPseudofunctor, f).obj w) ≫
        scalarActionPullbackAt (S := S) (X := X) (Z := Z) q p A.action f s
          (A.restrictSection f s) w.fst := by
  dsimp only
  intro T T' f s w
  let σW := fun (T : Scheme.{u}) (s : Γ(T, ⊤)) =>
    scalarSectionOnTest (S := S) (X := Y) (Z := WW) QY pY T s
  let σZ := fun (T : Scheme.{u}) (s : Γ(T, ⊤)) =>
    scalarSectionOnTest (S := S) (X := X) (Z := Z) q p T s
  let φ := fun (T : Scheme.{u}) (s : Γ(T, ⊤)) (w0 : fibre(WW, T)) =>
    (A.componentwiseProjOfLifts g pY gOver N O L nA nB oA oB eA eB hN).1 T s w0
  let x := (σW T s).obj w
  let x' := (σW T' (f.appTop s)).obj (restriction((twoFibreProductStack q g).toSchPseudofunctor, f).obj w)
  have hφsnd : (φ T s w).hom.snd = at2(nB.hom, T, x) := rfl
  have hφ'snd : (φ T' (f.appTop s) (restriction((twoFibreProductStack q g).toSchPseudofunctor, f).obj w)).hom.snd =
      at2(nB.hom, T', x') := rfl
  have hφfstSnd : (φ T s w).hom.fst.snd =
      (at2(nA.hom, T, x)).snd ≫ at2(oB.hom, T, x) ≫ w.iso.inv := rfl
  have hφ'fstSnd : (φ T' (f.appTop s) (restriction((twoFibreProductStack q g).toSchPseudofunctor, f).obj w)).hom.fst.snd =
      (at2(nA.hom, T', x')).snd ≫ at2(oB.hom, T', x') ≫
        (restriction((twoFibreProductStack q g).toSchPseudofunctor, f).obj w).iso.inv := rfl
  have hmProj : ((A.componentwiseProjOfLifts g pY gOver N O L nA nB oA oB eA eB hN).2 T s).hom.app w =
      at2(eA.hom, T, x) ≫ atTest(A.action, T).map (φ T s w).hom := rfl
  have hmProj' : ((A.componentwiseProjOfLifts g pY gOver N O L nA nB oA oB eA eB hN).2 T'
        (f.appTop s)).hom.app (restriction((twoFibreProductStack q g).toSchPseudofunctor, f).obj w) =
      at2(eA.hom, T', x') ≫ atTest(A.action, T').map
        (φ T' (f.appTop s) (restriction((twoFibreProductStack q g).toSchPseudofunctor, f).obj w)).hom := rfl
  have hNatComp : ∀ {K L M : SchPseudofunctor.{u}} (α : K ⟶ L) (β : L ⟶ M)
      {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (ψ : a ⟶ b) (y : K.obj a),
      ((α ≫ β).naturality ψ).hom.toNatTrans.app y =
        (β.app b).toFunctor.map ((α.naturality ψ).hom.toNatTrans.app y) ≫
          (β.naturality ψ).hom.toNatTrans.app ((α.app a).toFunctor.obj y) := by
    intro K L M α β a b ψ y
    simp
  have hFstNat : ∀ {F G H : SchPseudofunctor.{u}} (α : F ⟶ G) (β : H ⟶ G)
      {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (ψ : a ⟶ b)
      (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} α β).obj a),
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α β).naturality ψ).hom.toNatTrans.app y =
        𝟙 _ := by
    intro F G H α β a b ψ y
    rfl
  have hSndNat : ∀ {F G H : SchPseudofunctor.{u}} (α : F ⟶ G) (β : H ⟶ G)
      {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (ψ : a ⟶ b)
      (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} α β).obj a),
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} α β).naturality ψ).hom.toNatTrans.app y =
        𝟙 _ := by
    intro F G H α β a b ψ y
    rfl
  have hE := congrArg (fun t => t.toNatTrans.app x) (eA.hom.as.naturality f.op.toLoc)
  simp only [Cat.Hom.toNatTrans_comp, NatTrans.comp_app, Cat.whiskerLeft_toNatTrans,
    Cat.whiskerRight_toNatTrans, Functor.whiskerLeft_app, Functor.whiskerRight_app] at hE
  rw [hNatComp, hNatComp, hFstNat] at hE
  erw [Category.comp_id] at hE
  have hNB := congrArg (fun t => t.toNatTrans.app x) (nB.hom.as.naturality f.op.toLoc)
  simp only [Cat.Hom.toNatTrans_comp, NatTrans.comp_app, Cat.whiskerLeft_toNatTrans,
    Cat.whiskerRight_toNatTrans, Functor.whiskerLeft_app, Functor.whiskerRight_app] at hNB
  rw [hNatComp, hNatComp, hSndNat, hSndNat, hFstNat] at hNB
  have hNA := congrArg (fun t => t.toNatTrans.app x) (nA.hom.as.naturality f.op.toLoc)
  simp only [Cat.Hom.toNatTrans_comp, NatTrans.comp_app, Cat.whiskerLeft_toNatTrans,
    Cat.whiskerRight_toNatTrans, Functor.whiskerLeft_app, Functor.whiskerRight_app] at hNA
  rw [hNatComp, hFstNat] at hNA
  have hOB := congrArg (fun t => t.toNatTrans.app x) (oB.hom.as.naturality f.op.toLoc)
  simp only [Cat.Hom.toNatTrans_comp, NatTrans.comp_app, Cat.whiskerLeft_toNatTrans,
    Cat.whiskerRight_toNatTrans, Functor.whiskerLeft_app, Functor.whiskerRight_app] at hOB
  rw [hNatComp, hNatComp, hNatComp, hSndNat, hSndNat, hFstNat] at hOB
  erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id, Category.comp_id]
    at hNB
  erw [Category.comp_id] at hNA
  erw [CategoryTheory.Functor.map_id, Category.comp_id, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.comp_id] at hOB
  have hNBclean : at2(nB.hom, T', restriction(DOM, f).obj x) =
      ((N.naturality f.op.toLoc).hom.toNatTrans.app x).snd ≫
        restriction(Z.toSchPseudofunctor, f).map (at2(nB.hom, T, x)) := hNB
  have hNAclean : at2(nA.hom, T', restriction(DOM, f).obj x) ≫
        (O.naturality f.op.toLoc).hom.toNatTrans.app x =
      ((N.naturality f.op.toLoc).hom.toNatTrans.app x).fst ≫
        restriction(a1OfX X p, f).map (at2(nA.hom, T, x)) := hNA
  have hOBclean : at2(oB.hom, T', restriction(DOM, f).obj x) ≫
        (g.naturality f.op.toLoc).hom.toNatTrans.app
          (atTest(fst[snd[LINE, pY], QY] ≫ snd[LINE, pY], T).obj x) =
      ((O.naturality f.op.toLoc).hom.toNatTrans.app x).snd ≫
        restriction(X.toSchPseudofunctor, f).map (at2(oB.hom, T, x)) := hOB
  have hnA_rW := (nA.hom.as.app ⟨op T'⟩).toNatTrans.naturality
    ((restrictSectionW f s).hom.app w)
  have hnB_rW := (nB.hom.as.app ⟨op T'⟩).toNatTrans.naturality
    ((restrictSectionW f s).hom.app w)
  have hoB_rW := (oB.hom.as.app ⟨op T'⟩).toNatTrans.naturality
    ((restrictSectionW f s).hom.app w)
  have heA_rW := (eA.hom.as.app ⟨op T'⟩).toNatTrans.naturality
    ((restrictSectionW f s).hom.app w)
  have hnA_rWclean : (atTest(N, T').map ((restrictSectionW f s).hom.app w)).fst ≫
        at2(nA.hom, T', restriction(DOM, f).obj x) =
      at2(nA.hom, T', x') ≫ atTest(O, T').map ((restrictSectionW f s).hom.app w) := hnA_rW
  have hnB_rWclean : (atTest(N, T').map ((restrictSectionW f s).hom.app w)).snd ≫
        at2(nB.hom, T', restriction(DOM, f).obj x) =
      at2(nB.hom, T', x') ≫
        atTest(snd[snd[LINE, pY], QY] ≫ fst[q, g], T').map
          ((restrictSectionW f s).hom.app w) := hnB_rW
  have hoB_rWclean : (atTest(O, T').map ((restrictSectionW f s).hom.app w)).snd ≫
        at2(oB.hom, T', restriction(DOM, f).obj x) =
      at2(oB.hom, T', x') ≫
        atTest(g, T').map (atTest(fst[snd[LINE, pY], QY] ≫ snd[LINE, pY], T').map
          ((restrictSectionW f s).hom.app w)) := hoB_rW
  have heA_rWclean : atTest(fst[q, g], T').map (atTest(L, T').map
        ((restrictSectionW f s).hom.app w)) ≫
        at2(eA.hom, T', restriction(DOM, f).obj x) =
      at2(eA.hom, T', x') ≫ atTest(A.action, T').map (atTest(N, T').map
        ((restrictSectionW f s).hom.app w)) := heA_rW
  have hrZsnd : ((A.restrictSection f s).hom.app w.fst).snd = 𝟙 _ :=
    A.coherence.2.2.2.2.2.2.1 f s w.fst
  have hw'hom : (restriction((twoFibreProductStack q g).toSchPseudofunctor, f).obj w).iso.hom =
      (q.naturality f.op.toLoc).hom.toNatTrans.app w.fst ≫
        restriction(X.toSchPseudofunctor, f).map w.iso.hom ≫
        (g.naturality f.op.toLoc).inv.toNatTrans.app w.snd := rfl
  have hqnat : (q.naturality f.op.toLoc).hom.toNatTrans.app w.fst ≫
      (q.naturality f.op.toLoc).inv.toNatTrans.app w.fst = 𝟙 _ := by
    have h := congrArg (fun t => t.toNatTrans.app w.fst)
      ((q.naturality f.op.toLoc).hom_inv_id)
    simp only [Cat.Hom.toNatTrans_comp, NatTrans.comp_app, Cat.Hom.toNatTrans_id,
      NatTrans.id_app] at h
    exact h
  have hqnat' : (q.naturality f.op.toLoc).inv.toNatTrans.app w.fst ≫
      (q.naturality f.op.toLoc).hom.toNatTrans.app w.fst = 𝟙 _ := by
    have h := congrArg (fun t => t.toNatTrans.app w.fst)
      ((q.naturality f.op.toLoc).inv_hom_id)
    simp only [Cat.Hom.toNatTrans_comp, NatTrans.comp_app, Cat.Hom.toNatTrans_id,
      NatTrans.id_app] at h
    exact h
  have hgnat : (g.naturality f.op.toLoc).inv.toNatTrans.app w.snd ≫
      (g.naturality f.op.toLoc).hom.toNatTrans.app w.snd = 𝟙 _ := by
    have h := congrArg (fun t => t.toNatTrans.app w.snd)
      ((g.naturality f.op.toLoc).inv_hom_id)
    simp only [Cat.Hom.toNatTrans_comp, NatTrans.comp_app, Cat.Hom.toNatTrans_id,
      NatTrans.id_app] at h
    exact h
  have hw'inv : (restriction((twoFibreProductStack q g).toSchPseudofunctor, f).obj w).iso.inv =
      (g.naturality f.op.toLoc).hom.toNatTrans.app w.snd ≫
        restriction(X.toSchPseudofunctor, f).map w.iso.inv ≫
        (q.naturality f.op.toLoc).inv.toNatTrans.app w.fst := by
    have hhom : (restriction((twoFibreProductStack q g).toSchPseudofunctor, f).obj w).iso.hom ≫
        ((g.naturality f.op.toLoc).hom.toNatTrans.app w.snd ≫
          restriction(X.toSchPseudofunctor, f).map w.iso.inv ≫
          (q.naturality f.op.toLoc).inv.toNatTrans.app w.fst) = 𝟙 _ := by
      rw [hw'hom]
      have hmid : restriction(X.toSchPseudofunctor, f).map w.iso.hom ≫
          restriction(X.toSchPseudofunctor, f).map w.iso.inv = 𝟙 _ := by
        rw [← CategoryTheory.Functor.map_comp, w.iso.hom_inv_id,
          CategoryTheory.Functor.map_id]
      simp only [Category.assoc]
      rw [reassoc_of% hgnat, reassoc_of% hmid]
      simp only [hqnat]
      rfl
    calc (restriction((twoFibreProductStack q g).toSchPseudofunctor, f).obj w).iso.inv
        = (restriction((twoFibreProductStack q g).toSchPseudofunctor, f).obj w).iso.inv ≫
          𝟙 _ := (Category.comp_id _).symm
      _ = (restriction((twoFibreProductStack q g).toSchPseudofunctor, f).obj w).iso.inv ≫
          ((restriction((twoFibreProductStack q g).toSchPseudofunctor, f).obj w).iso.hom ≫
            ((g.naturality f.op.toLoc).hom.toNatTrans.app w.snd ≫
              restriction(X.toSchPseudofunctor, f).map w.iso.inv ≫
              (q.naturality f.op.toLoc).inv.toNatTrans.app w.fst)) := by rw [hhom]
      _ = ((restriction((twoFibreProductStack q g).toSchPseudofunctor, f).obj w).iso.inv ≫
          (restriction((twoFibreProductStack q g).toSchPseudofunctor, f).obj w).iso.hom) ≫
            ((g.naturality f.op.toLoc).hom.toNatTrans.app w.snd ≫
              restriction(X.toSchPseudofunctor, f).map w.iso.inv ≫
              (q.naturality f.op.toLoc).inv.toNatTrans.app w.fst) :=
        (Category.assoc _ _ _).symm
      _ = (g.naturality f.op.toLoc).hom.toNatTrans.app w.snd ≫
          restriction(X.toSchPseudofunctor, f).map w.iso.inv ≫
          (q.naturality f.op.toLoc).inv.toNatTrans.app w.fst := by
        rw [(restriction((twoFibreProductStack q g).toSchPseudofunctor, f).obj w).iso.inv_hom_id,
          Category.id_comp]
  have hright : (restriction(actionDomain X Z q p, f).obj ((σZ T s).obj w.fst)).iso.hom =
      (q.naturality f.op.toLoc).inv.toNatTrans.app w.fst := by
    calc (restriction(actionDomain X Z q p, f).obj ((σZ T s).obj w.fst)).iso.hom
        = (snd[LINE, p].naturality f.op.toLoc).hom.toNatTrans.app (((σZ T s).obj w.fst).fst) ≫
          restriction(X.toSchPseudofunctor, f).map (𝟙 _) ≫
          (q.naturality f.op.toLoc).inv.toNatTrans.app w.fst := rfl
      _ = (q.naturality f.op.toLoc).inv.toNatTrans.app w.fst := by
        rw [hSndNat, CategoryTheory.Functor.map_id, Category.id_comp]
        exact Category.id_comp _
  have hρ : ((A.restrictSection f s).hom.app w.fst).fst.snd =
      (q.naturality f.op.toLoc).hom.toNatTrans.app w.fst := by
    have hw' := CategoricalPullback.Hom.w' ((A.restrictSection f s).hom.app w.fst)
    have hrightInv : (restriction(actionDomain X Z q p, f).obj
        ((σZ T s).obj w.fst)).iso.inv =
        (q.naturality f.op.toLoc).hom.toNatTrans.app w.fst := by
      have hhom : (restriction(actionDomain X Z q p, f).obj ((σZ T s).obj w.fst)).iso.hom ≫
          (q.naturality f.op.toLoc).hom.toNatTrans.app w.fst = 𝟙 _ := by
        rw [hright]
        exact hqnat'
      calc (restriction(actionDomain X Z q p, f).obj ((σZ T s).obj w.fst)).iso.inv
          = (restriction(actionDomain X Z q p, f).obj ((σZ T s).obj w.fst)).iso.inv ≫
            𝟙 _ := (Category.comp_id _).symm
        _ = (restriction(actionDomain X Z q p, f).obj ((σZ T s).obj w.fst)).iso.inv ≫
            ((restriction(actionDomain X Z q p, f).obj ((σZ T s).obj w.fst)).iso.hom ≫
              (q.naturality f.op.toLoc).hom.toNatTrans.app w.fst) := by rw [hhom]
        _ = ((restriction(actionDomain X Z q p, f).obj ((σZ T s).obj w.fst)).iso.inv ≫
            (restriction(actionDomain X Z q p, f).obj ((σZ T s).obj w.fst)).iso.hom) ≫
              (q.naturality f.op.toLoc).hom.toNatTrans.app w.fst :=
          (Category.assoc _ _ _).symm
        _ = (q.naturality f.op.toLoc).hom.toNatTrans.app w.fst := by
          rw [(restriction(actionDomain X Z q p, f).obj ((σZ T s).obj w.fst)).iso.inv_hom_id,
            Category.id_comp]
    have hleftInv : ((σZ T' (f.appTop s)).obj
        (restriction(Z.toSchPseudofunctor, f).obj w.fst)).iso.inv = 𝟙 _ := by
      have h1 : ((σZ T' (f.appTop s)).obj
          (restriction(Z.toSchPseudofunctor, f).obj w.fst)).iso.hom = 𝟙 _ := rfl
      have h2 : ((σZ T' (f.appTop s)).obj
          (restriction(Z.toSchPseudofunctor, f).obj w.fst)).iso = Iso.refl _ := by
        apply Iso.ext
        exact h1
      rw [h2]
      rfl
    have hw'' : atTest(q, T').map ((A.restrictSection f s).hom.app w.fst).snd ≫
        (restriction(actionDomain X Z q p, f).obj ((σZ T s).obj w.fst)).iso.inv =
      ((σZ T' (f.appTop s)).obj (restriction(Z.toSchPseudofunctor, f).obj w.fst)).iso.inv ≫
        atTest(snd[LINE, p], T').map ((A.restrictSection f s).hom.app w.fst).fst := hw'
    rw [hrightInv, hleftInv, hrZsnd, CategoryTheory.Functor.map_id, Category.id_comp,
      Category.id_comp] at hw''
    exact hw''.symm
  have hRestrSnd : ∀ {a b : (actionDomain X Z q p).obj ⟨op T⟩} (h : a ⟶ b),
      (restriction(actionDomain X Z q p, f).map h).snd =
        restriction(Z.toSchPseudofunctor, f).map h.snd := fun h => rfl
  have hRestrFstSnd : ∀ {a b : (actionDomain X Z q p).obj ⟨op T⟩} (h : a ⟶ b),
      ((restriction(actionDomain X Z q p, f).map h).fst).snd =
        restriction(X.toSchPseudofunctor, f).map h.fst.snd := fun h => rfl
  have hRestrA1Snd : ∀ {a b : (a1OfX X p).obj ⟨op T⟩} (h : a ⟶ b),
      (restriction(a1OfX X p, f).map h).snd =
        restriction(X.toSchPseudofunctor, f).map h.snd := fun h => rfl
  have hnB_rWclean2 : (atTest(N, T').map ((restrictSectionW f s).hom.app w)).snd ≫
        at2(nB.hom, T', restriction(DOM, f).obj x) =
      at2(nB.hom, T', x') ≫
        atTest(snd[snd[LINE, pY], QY] ≫ fst[q, g], T').map
          ((restrictSectionW f s).hom.app w) := hnB_rW
  have hOBclean2 : at2(oB.hom, T', restriction(DOM, f).obj x) ≫
        (g.naturality f.op.toLoc).hom.toNatTrans.app w.snd =
      ((O.naturality f.op.toLoc).hom.toNatTrans.app x).snd ≫
        restriction(X.toSchPseudofunctor, f).map (at2(oB.hom, T, x)) := hOBclean
  have hNAcleanSnd : ((N.naturality f.op.toLoc).hom.toNatTrans.app x).fst.snd ≫
        restriction(X.toSchPseudofunctor, f).map (at2(nA.hom, T, x)).snd =
      (at2(nA.hom, T', restriction(DOM, f).obj x)).snd ≫
        ((O.naturality f.op.toLoc).hom.toNatTrans.app x).snd :=
    (congrArg CategoricalPullback.Hom.snd hNAclean).symm
  have hnA_rWcleanSnd : (atTest(N, T').map ((restrictSectionW f s).hom.app w)).fst.snd ≫
        (at2(nA.hom, T', restriction(DOM, f).obj x)).snd =
      (at2(nA.hom, T', x')).snd ≫
        (atTest(O, T').map ((restrictSectionW f s).hom.app w)).snd :=
    congrArg CategoricalPullback.Hom.snd hnA_rWclean
  have hoB_rWclean2 : (atTest(O, T').map ((restrictSectionW f s).hom.app w)).snd ≫
        at2(oB.hom, T', restriction(DOM, f).obj x) =
      at2(oB.hom, T', x') := by
    have hinner : atTest(fst[snd[LINE, pY], QY] ≫ snd[LINE, pY], T').map
        ((restrictSectionW f s).hom.app w) = 𝟙 _ := by
      have h1 : atTest(fst[snd[LINE, pY], QY] ≫ snd[LINE, pY], T').map
          ((restrictSectionW f s).hom.app w) =
          atTest(snd[LINE, pY], T').map (atTest(fst[snd[LINE, pY], QY], T').map
            ((restrictSectionW f s).hom.app w)) := rfl
      have h2 : atTest(fst[snd[LINE, pY], QY], T').map
          ((restrictSectionW f s).hom.app w) =
          ((restrictSectionW f s).hom.app w).fst := rfl
      calc atTest(fst[snd[LINE, pY], QY] ≫ snd[LINE, pY], T').map
            ((restrictSectionW f s).hom.app w)
          = atTest(snd[LINE, pY], T').map (atTest(fst[snd[LINE, pY], QY], T').map
              ((restrictSectionW f s).hom.app w)) := rfl
        _ = atTest(snd[LINE, pY], T').map
              (((restrictSectionW f s).hom.app w).fst) := by rw [h2]
        _ = 𝟙 _ := hRWfstSnd f s w
    calc (atTest(O, T').map ((restrictSectionW f s).hom.app w)).snd ≫
          at2(oB.hom, T', restriction(DOM, f).obj x)
        = at2(oB.hom, T', x') ≫ atTest(g, T').map (atTest(fst[snd[LINE, pY], QY] ≫
            snd[LINE, pY], T').map ((restrictSectionW f s).hom.app w)) := hoB_rWclean
      _ = at2(oB.hom, T', x') ≫ atTest(g, T').map (𝟙 _) := by
        rw [hinner]
        rfl
      _ = at2(oB.hom, T', x') := by
        rw [CategoryTheory.Functor.map_id]
        exact Category.comp_id _
  have hnB_rWrhs : atTest(snd[snd[LINE, pY], QY] ≫ fst[q, g], T').map
      ((restrictSectionW f s).hom.app w) = 𝟙 _ := by
    have h1 : atTest(snd[snd[LINE, pY], QY] ≫ fst[q, g], T').map
        ((restrictSectionW f s).hom.app w) =
        atTest(fst[q, g], T').map (atTest(snd[snd[LINE, pY], QY], T').map
          ((restrictSectionW f s).hom.app w)) := rfl
    have h2 : atTest(snd[snd[LINE, pY], QY], T').map
        ((restrictSectionW f s).hom.app w) =
        ((restrictSectionW f s).hom.app w).snd := rfl
    calc atTest(snd[snd[LINE, pY], QY] ≫ fst[q, g], T').map
          ((restrictSectionW f s).hom.app w)
        = atTest(fst[q, g], T').map (atTest(snd[snd[LINE, pY], QY], T').map
            ((restrictSectionW f s).hom.app w)) := rfl
      _ = atTest(fst[q, g], T').map
            (((restrictSectionW f s).hom.app w).snd) := by rw [h2]
      _ = atTest(fst[q, g], T').map (𝟙 _) := by rw [hRWsnd f s w]
      _ = 𝟙 _ := CategoryTheory.Functor.map_id _ _
  have hΦ : atTest(N, T').map ((restrictSectionW f s).hom.app w) ≫
        (N.naturality f.op.toLoc).hom.toNatTrans.app x ≫
        restriction(actionDomain X Z q p, f).map (φ T s w).hom =
      (φ T' (f.appTop s) (restriction((twoFibreProductStack q g).toSchPseudofunctor, f).obj w)).hom ≫
        (A.restrictSection f s).hom.app w.fst := by
    apply CategoricalPullback.hom_ext
    · apply CategoricalPullback.hom_ext
      · exact Discrete.hom_eq
      · rw [CategoricalPullback.comp_fst, CategoricalPullback.comp_fst,
          CategoricalPullback.comp_snd, CategoricalPullback.comp_snd,
          hRestrFstSnd, hφfstSnd, CategoryTheory.Functor.map_comp,
          CategoryTheory.Functor.map_comp]
        try simp only [Category.assoc]
        rw [reassoc_of% hNAcleanSnd]
        try simp only [Category.assoc]
        rw [reassoc_of% hOBclean2.symm]
        try simp only [Category.assoc]
        rw [reassoc_of% hnA_rWcleanSnd]
        try simp only [Category.assoc]
        rw [reassoc_of% hoB_rWclean2]
        try simp only [Category.assoc]
        rw [CategoricalPullback.comp_fst, CategoricalPullback.comp_snd, hφ'fstSnd,
          hw'inv, hρ]
        try simp only [Category.assoc]
        rw [hqnat']
        exact congrArg (fun t => (at2(nA.hom, T', x')).snd ≫ at2(oB.hom, T', x') ≫
          (g.naturality f.op.toLoc).hom.toNatTrans.app w.snd ≫ t)
          (Category.comp_id (restriction(X.toSchPseudofunctor, f).map w.iso.inv)).symm
    · rw [CategoricalPullback.comp_snd, CategoricalPullback.comp_snd, hRestrSnd, hφsnd,
        ← hNBclean, hnB_rWclean2, hnB_rWrhs, CategoricalPullback.comp_snd, hφ'snd, hrZsnd]
      exact (Category.comp_id _).trans (Category.comp_id _).symm
  have hFstMapEq : ∀ {a b : fibre(WW, T')} (h : a ⟶ b),
      h.fst = atTest(fst[q, g], T').map h := fun h => rfl
  have hActNat : (A.action.naturality f.op.toLoc).hom.toNatTrans.app
        (atTest(N, T).obj x) ≫
        restriction(Z.toSchPseudofunctor, f).map (atTest(A.action, T).map (φ T s w).hom) =
      atTest(A.action, T').map
        (restriction(actionDomain X Z q p, f).map (φ T s w).hom) ≫
        (A.action.naturality f.op.toLoc).hom.toNatTrans.app ((σZ T s).obj w.fst) :=
    ((A.action.naturality f.op.toLoc).hom.toNatTrans.naturality (φ T s w).hom).symm
  dsimp only [scalarActionPullbackAt]
  rw [hmProj, hmProj', CategoricalPullback.comp_fst, hFstMapEq, hFstMapEq,
    CategoryTheory.Functor.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% hE.symm]
  try simp only [Category.assoc]
  rw [reassoc_of% heA_rWclean]
  try simp only [Category.assoc]
  rw [hActNat]
  have hmap1 : ∀ {a b c : (actionDomain X Z q p).obj ⟨op T'⟩} (u : a ⟶ b) (v : b ⟶ c),
      atTest(A.action, T').map u ≫ atTest(A.action, T').map v =
        atTest(A.action, T').map (u ≫ v) := by
    intro a b c u v
    rw [CategoryTheory.Functor.map_comp]
  rw [reassoc_of% hmap1, reassoc_of% hmap1]
  simp only [Category.assoc]
  rw [hΦ, CategoryTheory.Functor.map_comp]
  simp only [Category.assoc]
  rfl


set_option backward.isDefEq.respectTransparency false in
/-- The base-changed multiplication map projects to the old action. -/
@[blueprint "pointed_contracting_a1_action_pullback_action_projection"]
theorem PointedContractingA1Action.pullbackActionProjection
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
    ∃ (mProj : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
      m T s ⋙ atTest(first, T) ≅ atTest(first, T) ⋙ A.m T s),
    ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : fibre(W, T)),
      atTest(q, T).map ((mProj T s).hom.app w) ≫
        scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over T s w.fst ≫ w.iso.hom =
      ((m T s).obj w).iso.hom ≫
        atTest(g, T).map (scalarOverAt (S := S) (X := Y) (Z := W) qY pY maps.2.1 maps.2.2 T s w) := by
  let lifts := A.pullbackActionLifts g pY gOver
  refine ⟨(A.componentwiseProjOfLifts g pY gOver lifts.onDomain lifts.onLine lifts.action
    lifts.domainFst lifts.domainSnd lifts.lineFst lifts.lineSnd lifts.actionFst
    lifts.actionSnd lifts.domain_coherence).2, ?_⟩
  exact A.componentwiseProjOfLifts_overX g pY gOver lifts.onDomain lifts.onLine lifts.action
    lifts.domainFst lifts.domainSnd lifts.lineFst lifts.lineSnd lifts.actionFst
    lifts.actionSnd lifts.action_coherence lifts.domain_coherence

end HodgeAtoms.Cones
