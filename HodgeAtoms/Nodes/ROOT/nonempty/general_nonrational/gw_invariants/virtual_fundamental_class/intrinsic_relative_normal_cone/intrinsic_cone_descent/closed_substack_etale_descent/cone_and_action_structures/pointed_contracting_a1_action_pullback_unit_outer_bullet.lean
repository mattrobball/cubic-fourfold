module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_m
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_unit_outer_fst_abstract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_unit_outer_snd_abstract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.coherent_unit_over_inv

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

set_option backward.isDefEq.respectTransparency false in
/-- The unit inverse through the first projection. -/
private theorem pullbackUnitOuterBulletFunitInv
    {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (aY : actionDomain Y (twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY ⟶
      (twoFibreProductStack q g).toSchPseudofunctor) :
    ∀ (mProj : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
        (scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T s ⋙ atTest(aY, T)) ⋙ atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T) ≅ atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T) ⋙ A.m T s)
      (unitIso : ∀ (T : Scheme.{u}), 𝟭 (fibre((twoFibreProductStack q g), T)) ≅ (scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T 1 ⋙ atTest(aY, T)))
      (hUnitProj : ∀ (T : Scheme.{u}) (w : fibre((twoFibreProductStack q g), T)),
        atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T).map ((unitIso T).hom.app w) ≫ (mProj T 1).hom.app w =
          (A.unitIso T).hom.app w.fst),
    ∀ (T : Scheme.{u}) (w : fibre((twoFibreProductStack q g), T)),
      atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T).map ((unitIso T).inv.app w) =
        (mProj T 1).hom.app w ≫ (A.unitIso T).inv.app w.fst := by
  intro mProj unitIso hUnitProj T w
  apply (cancel_epi (atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T).map ((unitIso T).hom.app w))).mp
  calc atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T).map ((unitIso T).hom.app w) ≫
          atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T).map ((unitIso T).inv.app w)
      = atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T).map ((unitIso T).hom.app w ≫ (unitIso T).inv.app w) := by
        rw [Functor.map_comp]
    _ = 𝟙 _ := by simp
    _ = atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T).map ((unitIso T).hom.app w) ≫
          ((mProj T 1).hom.app w ≫ (A.unitIso T).inv.app w.fst) := by
        rw [← Category.assoc, hUnitProj T w]
        exact (Iso.hom_inv_id_app (A.unitIso T) w.fst).symm

set_option backward.isDefEq.respectTransparency false in
/-- Transport of a scalar equality through the first-projection identification. -/
private theorem pullbackUnitOuterBulletEqMProj
    {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (aY : actionDomain Y (twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY ⟶
      (twoFibreProductStack q g).toSchPseudofunctor) :
    ∀ (mProj : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
        (scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T s ⋙ atTest(aY, T)) ⋙ atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T) ≅ atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T) ⋙ A.m T s),
    ∀ (T : Scheme.{u}) {c₁ c₂ : Γ(T, ⊤)} (h : c₁ = c₂)
      (w : fibre((twoFibreProductStack q g), T)),
      atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T).map
          (eqToHom (congrArg (fun c => ((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T c ⋙ atTest(aY, T))).obj w) h)) ≫
          (mProj T c₂).hom.app w =
        (mProj T c₁).hom.app w ≫
          eqToHom (congrArg (fun c => (A.m T c).obj w.fst) h) := by
  intro mProj T c₁ c₂ h w
  subst h
  simp

set_option backward.isDefEq.respectTransparency false in
/-- Transport of a scalar equality through the over-Y comparison. -/
private theorem pullbackUnitOuterBulletEqOver
    {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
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
/-- The over-Y comparisons are isomorphisms. -/
private theorem pullbackUnitOuterBulletIsoOver
    {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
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
      ((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T s).obj w),
    congrArg (fun t => (t.as.app ⟨op T⟩).toNatTrans.app
      ((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T s).obj w))
      aYOver.hom_inv_id,
    congrArg (fun t => (t.as.app ⟨op T⟩).toNatTrans.app
      ((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T s).obj w))
      aYOver.inv_hom_id⟩

set_option backward.isDefEq.respectTransparency false in
/-- Outer unit triangle, first projection, at concrete pullback data. -/
private theorem pullbackUnitOuterBulletOuterFst
    {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (aY : actionDomain Y (twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY ⟶
      (twoFibreProductStack q g).toSchPseudofunctor) :
    ∀ (mProj : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
        (scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T s ⋙ atTest(aY, T)) ⋙ atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T) ≅ atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T) ⋙ A.m T s)
      (unitIso : ∀ (T : Scheme.{u}), 𝟭 (fibre((twoFibreProductStack q g), T)) ≅ (scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T 1 ⋙ atTest(aY, T)))
      (assocIso : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)),
          (scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T (s * t) ⋙ atTest(aY, T)) ≅ (scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T t ⋙ atTest(aY, T)) ⋙ (scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T s ⋙ atTest(aY, T)))
      (component : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre((twoFibreProductStack q g), T)),
          ((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T (s * t) ⋙ atTest(aY, T))).obj w ≅ (((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T t ⋙ atTest(aY, T))) ⋙ ((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T s ⋙ atTest(aY, T)))).obj w)
      (hCompFirst : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre((twoFibreProductStack q g), T)),
          atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T).map ((component T s t w).hom) ≫
              (mProj T s).hom.app (((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T t ⋙ atTest(aY, T))).obj w) ≫
              (A.m T s).map ((mProj T t).hom.app w) =
            (mProj T (s * t)).hom.app w ≫ (A.assocIso T s t).hom.app w.fst)
      (hApp : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre((twoFibreProductStack q g), T)),
          (assocIso T s t).hom.app w = (component T s t w).hom)
      (hFunitInv : ∀ (T : Scheme.{u}) (w : fibre((twoFibreProductStack q g), T)),
          atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T).map ((unitIso T).inv.app w) =
            (mProj T 1).hom.app w ≫ (A.unitIso T).inv.app w.fst)
      (hNatInv : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (z : fibre((twoFibreProductStack q g), T)),
          (A.unitIso T).inv.app
              (((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T s ⋙ atTest(aY, T))).obj z).fst ≫
              (mProj T s).hom.app z =
            (A.m T 1).map ((mProj T s).hom.app z) ≫
              (A.unitIso T).inv.app ((A.m T s).obj z.fst))
      (hAout : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (z : fibre((twoFibreProductStack q g), T)),
          (A.assocIso T 1 s).hom.app z.fst ≫
              (A.unitIso T).inv.app ((A.m T s).obj z.fst) =
            eqToHom (congrArg (fun c => (A.m T c).obj z.fst) (one_mul s)))
      (hEqMProj : ∀ (T : Scheme.{u}) {c₁ c₂ : Γ(T, ⊤)} (h : c₁ = c₂)
          (w : fibre((twoFibreProductStack q g), T)),
          atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T).map
              (eqToHom (congrArg (fun c => ((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T c ⋙ atTest(aY, T))).obj w) h)) ≫
              (mProj T c₂).hom.app w =
            (mProj T c₁).hom.app w ≫
              eqToHom (congrArg (fun c => (A.m T c).obj w.fst) h)),
    ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (z : fibre((twoFibreProductStack q g), T)),
      atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T).map
          ((assocIso T 1 s).hom.app z ≫
            (unitIso T).inv.app (((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T s ⋙ atTest(aY, T))).obj z)) =
        atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T).map
          (eqToHom (congrArg (fun c => ((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T c ⋙ atTest(aY, T))).obj z) (one_mul s))) := by
  intro mProj unitIso assocIso component hCompFirst hApp hFunitInv hNatInv hAout hEqMProj T s z
  have hCF := hCompFirst T 1 s z
  rw [← hApp T 1 s z] at hCF
  exact pullbackUnitOuterFstAbstract (mProj T 1) (mProj T s) (mProj T (1 * s))
    (unitIso T) (A.unitIso T) (A.assocIso T 1 s) ((assocIso T 1 s).hom.app z)
    hCF (hFunitInv T (((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T s ⋙ atTest(aY, T))).obj z)) (hNatInv T s z) (hAout T s z)
    (hEqMProj T (one_mul s) z)

set_option backward.isDefEq.respectTransparency false in
/-- Outer unit triangle, second projection, at concrete pullback data. -/
private theorem pullbackUnitOuterBulletOuterSnd
    {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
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
    ∀ (unitIso : ∀ (T : Scheme.{u}), 𝟭 (fibre((twoFibreProductStack q g), T)) ≅ (scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T 1 ⋙ atTest(aY, T)))
      (assocIso : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)),
          (scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T (s * t) ⋙ atTest(aY, T)) ≅ (scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T t ⋙ atTest(aY, T)) ⋙ (scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T s ⋙ atTest(aY, T)))
      (component : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre((twoFibreProductStack q g), T)),
          ((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T (s * t) ⋙ atTest(aY, T))).obj w ≅ (((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T t ⋙ atTest(aY, T))) ⋙ ((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T s ⋙ atTest(aY, T)))).obj w)
      (hCompOver : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (z : fibre((twoFibreProductStack q g), T)),
          atTest((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g), T).map ((component T s t z).hom) ≫
              over(T, s, (((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T t ⋙ atTest(aY, T))).obj z)) ≫
              over(T, t, z) =
            over(T, s * t, z))
      (hApp : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre((twoFibreProductStack q g), T)),
          (assocIso T s t).hom.app w = (component T s t w).hom)
      (hQunitInv : ∀ (T : Scheme.{u}) (w : fibre((twoFibreProductStack q g), T)),
          atTest((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g), T).map ((unitIso T).inv.app w) = over(T, 1, w))
      (hEqOver : ∀ (T : Scheme.{u}) {c₁ c₂ : Γ(T, ⊤)} (h : c₁ = c₂)
          (w : fibre((twoFibreProductStack q g), T)),
          atTest((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g), T).map
              (eqToHom (congrArg (fun c => ((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T c ⋙ atTest(aY, T))).obj w) h)) ≫
              over(T, c₂, w) =
            over(T, c₁, w))
      (hIsoOver : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : fibre((twoFibreProductStack q g), T)),
          IsIso (over(T, s, w))),
    ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (z : fibre((twoFibreProductStack q g), T)),
      atTest((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g), T).map
          ((assocIso T 1 s).hom.app z ≫
            (unitIso T).inv.app (((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T s ⋙ atTest(aY, T))).obj z)) =
        atTest((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g), T).map
          (eqToHom (congrArg (fun c => ((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T c ⋙ atTest(aY, T))).obj z) (one_mul s))) := by
  intro unitIso assocIso component hCompOver hApp hQunitInv hEqOver hIsoOver T s z
  have hCO := hCompOver T 1 s z
  rw [← hApp T 1 s z] at hCO
  haveI := hIsoOver T s z
  exact pullbackUnitOuterSndAbstract (unitIso T)
    (fun w => over(T, s, w)) (fun w => over(T, 1, w)) (fun w => over(T, 1 * s, w))
    ((assocIso T 1 s).hom.app z) hCO (hQunitInv T (((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T s ⋙ atTest(aY, T))).obj z))
    (hEqOver T (one_mul s) z)

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the original unit inverse at the first-projection identification. -/
private theorem pullbackUnitOuterBulletNatInv
    {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (aY : actionDomain Y (twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY ⟶
      (twoFibreProductStack q g).toSchPseudofunctor) :
    ∀ (mProj : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
        (scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T s ⋙ atTest(aY, T)) ⋙ atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T) ≅ atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T) ⋙ A.m T s),
    ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (z : fibre((twoFibreProductStack q g), T)),
      (A.unitIso T).inv.app
          (((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T s ⋙ atTest(aY, T))).obj z).fst ≫
          (mProj T s).hom.app z =
        (A.m T 1).map ((mProj T s).hom.app z) ≫
          (A.unitIso T).inv.app ((A.m T s).obj z.fst) := by
  intro mProj T s z
  exact ((A.unitIso T).inv.naturality ((mProj T s).hom.app z)).symm

set_option backward.isDefEq.respectTransparency false in
/-- The outer unit triangle for the original action. -/
private theorem pullbackUnitOuterBulletAout
    {S : Scheme.{u}} {X Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p) :
    ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (z : fibre(Z, T)),
      (A.assocIso T 1 s).hom.app z ≫
          (A.unitIso T).inv.app ((A.m T s).obj z) =
        eqToHom (congrArg (fun c => (A.m T c).obj z) (one_mul s)) := by
  intro T s z
  exact A.coherence.2.2.2.1 T s z

set_option backward.isDefEq.respectTransparency false in
/-- The outer unit triangle from its first and second projection equalities. -/
private theorem pullbackUnitOuterBulletExt
    {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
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
    let W := twoFibreProductStack q g
    let qY := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g
    let first := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g
    let m := fun (T : Scheme.{u}) (s : Γ(T, ⊤)) =>
      scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙ atTest(aY, T)
    ∀ (unitIso : ∀ (T : Scheme.{u}), 𝟭 (fibre(W, T)) ≅ m T 1)
      (assocIso : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)), m T (s * t) ≅ m T t ⋙ m T s)
      (hFst : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (z : fibre(W, T)),
          atTest(first, T).map
              ((assocIso T 1 s).hom.app z ≫ (unitIso T).inv.app ((m T s).obj z)) =
            atTest(first, T).map
              (eqToHom (congrArg (fun c => (m T c).obj z) (one_mul s))))
      (hSnd : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (z : fibre(W, T)),
          atTest(qY, T).map
              ((assocIso T 1 s).hom.app z ≫ (unitIso T).inv.app ((m T s).obj z)) =
            atTest(qY, T).map
              (eqToHom (congrArg (fun c => (m T c).obj z) (one_mul s)))),
    ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (z : fibre(W, T)),
      (assocIso T 1 s).hom.app z ≫ (unitIso T).inv.app ((m T s).obj z) =
        eqToHom (congrArg (fun c => (m T c).obj z) (one_mul s)) := by
  intro W qY first m unitIso assocIso hFst hSnd T s z
  have hFstMap : ∀ {a b : fibre(W, T)} (φ : a ⟶ b),
      atTest(first, T).map φ = φ.fst := fun φ => rfl
  have hSndMap : ∀ {a b : fibre(W, T)} (φ : a ⟶ b),
      atTest(qY, T).map φ = φ.snd := fun φ => rfl
  apply CategoricalPullback.hom_ext
  · simp only [← hFstMap]
    exact hFst T s z
  · simp only [← hSndMap]
    exact hSnd T s z

set_option backward.isDefEq.respectTransparency false in
/-- The outer unit triangle for the pulled-back action. -/
@[blueprint "pointed_contracting_a1_action_pullback_unit_outer_bullet"]
theorem pullbackUnitOuterBullet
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
    (mProj : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
      (scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T s ⋙ atTest(aY, T)) ⋙ atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T) ≅ atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T) ⋙ A.m T s) →
    (unitIso : ∀ (T : Scheme.{u}), 𝟭 (fibre((twoFibreProductStack q g), T)) ≅ (scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T 1 ⋙ atTest(aY, T))) →
    (hUnit : coherentUnitOver Y (twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY aY aYOver unitIso) →
    (hUnitProj : ∀ (T : Scheme.{u}) (w : fibre((twoFibreProductStack q g), T)),
      atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T).map ((unitIso T).hom.app w) ≫ (mProj T 1).hom.app w =
        (A.unitIso T).hom.app w.fst) →
    (component : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre((twoFibreProductStack q g), T)),
        ((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T (s * t) ⋙ atTest(aY, T))).obj w ≅ (((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T t ⋙ atTest(aY, T))) ⋙ ((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T s ⋙ atTest(aY, T)))).obj w) →
    (hCompOver : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (z : fibre((twoFibreProductStack q g), T)),
      atTest((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g), T).map ((component T s t z).hom) ≫
        scalarOverAt (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY aY aYOver T s (((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T t ⋙ atTest(aY, T))).obj z) ≫ scalarOverAt (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY aY aYOver T t z = scalarOverAt (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY aY aYOver T (s * t) z) →
    (hCompFirst : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre((twoFibreProductStack q g), T)),
      atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T).map ((component T s t w).hom) ≫
        (mProj T s).hom.app (((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T t ⋙ atTest(aY, T))).obj w) ≫
        (A.m T s).map ((mProj T t).hom.app w) =
        (mProj T (s * t)).hom.app w ≫ (A.assocIso T s t).hom.app w.fst) →
    (assocIso : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)),
        (scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T (s * t) ⋙ atTest(aY, T)) ≅ (scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T t ⋙ atTest(aY, T)) ⋙ (scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T s ⋙ atTest(aY, T))) →
    (hApp : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre((twoFibreProductStack q g), T)),
      (assocIso T s t).hom.app w = (component T s t w).hom) →
    coherentUnitTriangleOuter Y (twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY aY unitIso assocIso := by
  intro mProj unitIso hUnit hUnitProj component hCompOver hCompFirst assocIso hApp
  exact pullbackUnitOuterBulletExt A g pY aY aYOver unitIso assocIso
    (pullbackUnitOuterBulletOuterFst A g pY aY mProj unitIso assocIso component hCompFirst hApp
      (pullbackUnitOuterBulletFunitInv A g pY aY mProj unitIso hUnitProj)
      (pullbackUnitOuterBulletNatInv A g pY aY mProj)
      (fun T s z => pullbackUnitOuterBulletAout A T s z.fst)
      (pullbackUnitOuterBulletEqMProj A g pY aY mProj))
    (pullbackUnitOuterBulletOuterSnd A g pY aY aYOver unitIso assocIso component hCompOver hApp
      (coherentUnitOver_inv Y (twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY aY aYOver unitIso hUnit)
      (pullbackUnitOuterBulletEqOver A g pY aY aYOver)
      (pullbackUnitOuterBulletIsoOver A g pY aY aYOver))


end HodgeAtoms.Cones
