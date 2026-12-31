module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_m
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_unit_inner_fst_abstract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_unit_inner_snd_abstract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.coherent_unit_over_inv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_scalar_over_at_facts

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
/-- Inner unit triangle, first projection, at concrete pullback data, for the inner unit bullet. -/
private theorem pullbackUnitInnerBulletInnerFst
    {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (aY : actionDomain Y (twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY ⟶
      (twoFibreProductStack q g).toSchPseudofunctor) :
    (mProj : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
      (scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T s ⋙ atTest(aY, T)) ⋙ atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T) ≅ atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T) ⋙ A.m T s) →
    (unitIso : ∀ (T : Scheme.{u}), 𝟭 (fibre((twoFibreProductStack q g), T)) ≅ (scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T 1 ⋙ atTest(aY, T))) →
    (assocIso : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)),
      (scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T (s * t) ⋙ atTest(aY, T)) ≅ (scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T t ⋙ atTest(aY, T)) ⋙ (scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T s ⋙ atTest(aY, T))) →
    (hCF : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre((twoFibreProductStack q g), T)),
      atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T).map ((assocIso T s t).hom.app w) ≫
          (mProj T s).hom.app (((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T t ⋙ atTest(aY, T))).obj w) ≫
          (A.m T s).map ((mProj T t).hom.app w) =
        (mProj T (s * t)).hom.app w ≫ (A.assocIso T s t).hom.app w.fst) →
    (hNatPs : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : fibre((twoFibreProductStack q g), T)),
      atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T).map
          (((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T s ⋙ atTest(aY, T))).map ((unitIso T).inv.app w)) ≫
          (mProj T s).hom.app w =
        (mProj T s).hom.app (((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T 1 ⋙ atTest(aY, T))).obj w) ≫
          (A.m T s).map (atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T).map ((unitIso T).inv.app w))) →
    (hFunitInv : ∀ (T : Scheme.{u}) (w : fibre((twoFibreProductStack q g), T)),
      atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T).map ((unitIso T).inv.app w) =
        (mProj T 1).hom.app w ≫ (A.unitIso T).inv.app w.fst) →
    (hAinn : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : fibre((twoFibreProductStack q g), T)),
      (A.assocIso T s 1).hom.app w.fst ≫
          (A.m T s).map ((A.unitIso T).inv.app w.fst) =
        eqToHom (congrArg (fun c => (A.m T c).obj w.fst) (mul_one s))) →
    (hEqMProj : ∀ (T : Scheme.{u}) {c₁ c₂ : Γ(T, ⊤)} (h : c₁ = c₂)
      (w : fibre((twoFibreProductStack q g), T)),
      atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T).map
          (eqToHom (congrArg (fun c => ((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T c ⋙ atTest(aY, T))).obj w) h)) ≫
            (mProj T c₂).hom.app w =
        (mProj T c₁).hom.app w ≫
          eqToHom (congrArg (fun c => (A.m T c).obj w.fst) h)) →
    ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : fibre((twoFibreProductStack q g), T)),
      atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T).map
          ((assocIso T s 1).hom.app w ≫
            ((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T s ⋙ atTest(aY, T))).map ((unitIso T).inv.app w)) =
        atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T).map
          (eqToHom (congrArg (fun c => ((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T c ⋙ atTest(aY, T))).obj w) (mul_one s))) := by
  intro mProj unitIso assocIso hCF hNatPs hFunitInv hAinn hEqMProj T s w
  exact pullbackUnitInnerFstAbstract (mProj T 1) (mProj T s) (mProj T (s * 1))
    (unitIso T) (A.unitIso T) (A.assocIso T s 1) ((assocIso T s 1).hom.app w)
    (hCF T s 1 w) (hNatPs T s w) (hFunitInv T w) (hAinn T s w)
    (hEqMProj T (mul_one s) w)

set_option backward.isDefEq.respectTransparency false in
/-- Inner unit triangle, second projection, at concrete pullback data, for the inner unit bullet. -/
private theorem pullbackUnitInnerBulletInnerSnd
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
    (unitIso : ∀ (T : Scheme.{u}), 𝟭 (fibre((twoFibreProductStack q g), T)) ≅ (scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T 1 ⋙ atTest(aY, T))) →
    (assocIso : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)),
      (scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T (s * t) ⋙ atTest(aY, T)) ≅ (scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T t ⋙ atTest(aY, T)) ⋙ (scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T s ⋙ atTest(aY, T))) →
    (hCO : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre((twoFibreProductStack q g), T)),
      atTest((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g), T).map ((assocIso T s t).hom.app w) ≫
          over(T, s, (((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T t ⋙ atTest(aY, T))).obj w)) ≫
          over(T, t, w) =
        over(T, s * t, w)) →
    (hOverRaw : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤))
      {a b : fibre((twoFibreProductStack q g), T)} (ψ : a ⟶ b),
      atTest((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g), T).map
          (((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T s ⋙ atTest(aY, T))).map ψ) ≫
            over(T, s, b) =
        over(T, s, a) ≫
          atTest((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g), T).map ψ) →
    (hQunitInv : ∀ (T : Scheme.{u}) (w : fibre((twoFibreProductStack q g), T)),
      atTest((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g), T).map ((unitIso T).inv.app w) =
        over(T, 1, w)) →
    (hEqOver : ∀ (T : Scheme.{u}) {c₁ c₂ : Γ(T, ⊤)} (h : c₁ = c₂)
      (w : fibre((twoFibreProductStack q g), T)),
      atTest((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g), T).map
          (eqToHom (congrArg (fun c => ((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T c ⋙ atTest(aY, T))).obj w) h)) ≫
            over(T, c₂, w) =
        over(T, c₁, w)) →
    (hIsoOver : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : fibre((twoFibreProductStack q g), T)),
      IsIso (over(T, s, w))) →
    ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : fibre((twoFibreProductStack q g), T)),
      atTest((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g), T).map
          ((assocIso T s 1).hom.app w ≫
            ((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T s ⋙ atTest(aY, T))).map ((unitIso T).inv.app w)) =
        atTest((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g), T).map
          (eqToHom (congrArg (fun c => ((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T c ⋙ atTest(aY, T))).obj w) (mul_one s))) := by
  intro unitIso assocIso hCO hOverRaw hQunitInv hEqOver hIsoOver T s w
  have := hIsoOver T s w
  exact pullbackUnitInnerSndAbstract (unitIso T)
    (fun u => over(T, s, u)) (fun u => over(T, 1, u)) (fun u => over(T, s * 1, u))
    ((assocIso T s 1).hom.app w) (hCO T s 1 w) (hOverRaw T s ((unitIso T).inv.app w))
    (hQunitInv T w) (hEqOver T (mul_one s) w)

set_option backward.isDefEq.respectTransparency false in
/-- Equality in a two-fibre-product fibre from the two projections, for the inner unit bullet. -/
private theorem pullbackUnitInnerBulletHomExt
    {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (T : Scheme.{u}) {Aobj Bobj : fibre((twoFibreProductStack q g), T)}
    {φ ψ : Aobj ⟶ Bobj}
    (h₁ : atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T).map φ =
      atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T).map ψ)
    (h₂ : atTest((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g), T).map φ =
      atTest((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g), T).map ψ) :
    φ = ψ := by
  apply CategoryTheory.Limits.CategoricalPullback.hom_ext
  · exact (CategoryTheory.Limits.CategoricalPullback.π₁_map _ _ φ).symm.trans
      (h₁.trans (CategoryTheory.Limits.CategoricalPullback.π₁_map _ _ ψ))
  · exact (CategoryTheory.Limits.CategoricalPullback.π₂_map _ _ φ).symm.trans
      (h₂.trans (CategoryTheory.Limits.CategoricalPullback.π₂_map _ _ ψ))

/-- The inner unit triangle for the pulled-back action. -/
@[blueprint "pointed_contracting_a1_action_pullback_unit_inner_bullet"]
theorem pullbackUnitInnerBullet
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
    coherentUnitTriangleInner Y (twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY aY unitIso assocIso := by
  intro mProj unitIso hUnit hUnitProj component hCompOver hCompFirst assocIso hApp
  intro T s w
  have hCF : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre((twoFibreProductStack q g), T)),
      atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T).map ((assocIso T s t).hom.app w) ≫
          (mProj T s).hom.app (((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T t ⋙ atTest(aY, T))).obj w) ≫
          (A.m T s).map ((mProj T t).hom.app w) =
        (mProj T (s * t)).hom.app w ≫ (A.assocIso T s t).hom.app w.fst := by
    intro T s t u
    rw [hApp T s t u]
    exact hCompFirst T s t u
  have hCO : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre((twoFibreProductStack q g), T)),
      atTest((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g), T).map ((assocIso T s t).hom.app w) ≫
          over(T, s, (((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T t ⋙ atTest(aY, T))).obj w)) ≫
          over(T, t, w) =
        over(T, s * t, w) := by
    intro T s t u
    rw [hApp T s t u]
    exact hCompOver T s t u
  have hNatPs : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : fibre((twoFibreProductStack q g), T)),
      atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T).map
          (((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T s ⋙ atTest(aY, T))).map ((unitIso T).inv.app w)) ≫
          (mProj T s).hom.app w =
        (mProj T s).hom.app (((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T 1 ⋙ atTest(aY, T))).obj w) ≫
          (A.m T s).map (atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T).map ((unitIso T).inv.app w)) := by
    intro T s u
    exact (mProj T s).hom.naturality ((unitIso T).inv.app u)
  have hAinn : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : fibre((twoFibreProductStack q g), T)),
      (A.assocIso T s 1).hom.app w.fst ≫
          (A.m T s).map ((A.unitIso T).inv.app w.fst) =
        eqToHom (congrArg (fun c => (A.m T c).obj w.fst) (mul_one s)) := by
    intro T s u
    exact A.coherence.2.2.2.2.1 T s u.fst
  have hEqMProj : ∀ (T : Scheme.{u}) {c₁ c₂ : Γ(T, ⊤)} (h : c₁ = c₂)
      (w : fibre((twoFibreProductStack q g), T)),
      atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T).map
          (eqToHom (congrArg (fun c => ((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T c ⋙ atTest(aY, T))).obj w) h)) ≫
            (mProj T c₂).hom.app w =
        (mProj T c₁).hom.app w ≫
          eqToHom (congrArg (fun c => (A.m T c).obj w.fst) h) := by
    intro T c₁ c₂ h w
    cases h
    exact (congrArg (· ≫ (mProj T c₁).hom.app w)
        (atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T).map_id
          ((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T c₁ ⋙ atTest(aY, T)).obj w))).trans
      ((Category.id_comp ((mProj T c₁).hom.app w)).trans
        (Category.comp_id ((mProj T c₁).hom.app w)).symm)
  have hFunitInv : ∀ (T : Scheme.{u}) (w : fibre((twoFibreProductStack q g), T)),
      atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T).map ((unitIso T).inv.app w) =
        (mProj T 1).hom.app w ≫ (A.unitIso T).inv.app w.fst := by
    intro T w
    let F := atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T)
    let u := F.map ((unitIso T).hom.app w)
    let uInv := F.map ((unitIso T).inv.app w)
    let m1 := (mProj T 1).hom.app w
    let aInv := (A.unitIso T).inv.app w.fst
    exact (Category.comp_id uInv).symm.trans <|
      (congrArg (uInv ≫ ·) (Iso.hom_inv_id_app (A.unitIso T) w.fst).symm).trans <|
      (congrArg (fun f => uInv ≫ (f ≫ aInv)) (hUnitProj T w).symm).trans <|
      (congrArg (uInv ≫ ·) (Category.assoc u m1 aInv)).trans <|
      (Category.assoc uInv u (m1 ≫ aInv)).symm.trans <|
      (congrArg (· ≫ (m1 ≫ aInv))
        (F.map_comp ((unitIso T).inv.app w) ((unitIso T).hom.app w)).symm).trans <|
      (congrArg (fun f => F.map f ≫ (m1 ≫ aInv))
        (Iso.inv_hom_id_app (unitIso T) w)).trans <|
      (congrArg (· ≫ (m1 ≫ aInv))
        (F.map_id ((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T 1 ⋙
          atTest(aY, T)).obj w))).trans <|
      Category.id_comp (m1 ≫ aInv)
  have hFst := pullbackUnitInnerBulletInnerFst A g pY aY mProj unitIso assocIso hCF hNatPs
    hFunitInv hAinn
    hEqMProj T s w
  have hSnd := pullbackUnitInnerBulletInnerSnd g pY aY aYOver unitIso assocIso hCO
    (pullbackUnitInnerBulletOverRaw g pY aY aYOver)
    (coherentUnitOver_inv Y (twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY aY aYOver unitIso hUnit)
    (pullbackUnitInnerBulletEqOver g pY aY aYOver)
    (pullbackUnitInnerBulletIsoOver g pY aY aYOver) T s w
  exact pullbackUnitInnerBulletHomExt g T hFst hSnd

end HodgeAtoms.Cones
