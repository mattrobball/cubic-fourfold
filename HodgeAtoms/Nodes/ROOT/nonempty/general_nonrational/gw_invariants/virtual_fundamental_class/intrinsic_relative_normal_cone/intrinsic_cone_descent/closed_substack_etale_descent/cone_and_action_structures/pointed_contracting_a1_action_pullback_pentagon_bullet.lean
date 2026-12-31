module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_m
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_pentagon_fst
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_scalar_over_at_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_pentagon_snd_gen_abstract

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
/-- The associativity pentagon of the original action, in `A.m` form. -/
private theorem pullbackPentagonBulletApent
    {S : Scheme.{u}} {X Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p) :
    ∀ T : Scheme.{u}, actionFunctorPentagon
      (fun s => scalarSectionOnTest q p T s ⋙ atTest(A.action, T)) (A.assocIso T) :=
  A.coherence.2.2.2.2.2.1

set_option backward.isDefEq.respectTransparency false in
/-- Associativity pentagon, second projection, for the pulled-back multiplication
comparison component. -/
private theorem pullbackPentagonBulletSnd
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
    ∀ (component : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre((twoFibreProductStack q g), T)),
          ((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T (s * t) ⋙ atTest(aY, T))).obj w ≅ (((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T t ⋙ atTest(aY, T))) ⋙ ((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T s ⋙ atTest(aY, T)))).obj w)
      (hCompOver : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (z : fibre((twoFibreProductStack q g), T)),
        atTest((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g), T).map ((component T s t z).hom) ≫
          scalarOverAt (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY aY aYOver T s (((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T t ⋙ atTest(aY, T))).obj z) ≫ scalarOverAt (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY aY aYOver T t z = scalarOverAt (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY aY aYOver T (s * t) z),
    ∀ (T : Scheme.{u}) (r s t : Γ(T, ⊤)) (z : fibre((twoFibreProductStack q g), T)),
      atTest((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g), T).map
          ((component T r (s * t) z).hom ≫
            (((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g)
              (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T r ⋙
              atTest(aY, T))).map ((component T s t z).hom))) =
        atTest((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g), T).map
          (eqToHom (congrArg (fun c =>
              ((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g)
                (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T c ⋙
                atTest(aY, T))).obj z) (mul_assoc r s t).symm) ≫
            (component T (r * s) t z).hom ≫
              (component T r s
                (((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g)
                  (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T t ⋙
                  atTest(aY, T))).obj z)).hom) := by
  intro component hCompOver T r s t z
  haveI := pullbackUnitInnerBulletIsoOver g pY aY aYOver T r
    (((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T s ⋙ atTest(aY, T))).obj
      (((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T t ⋙
        atTest(aY, T))).obj z))
  haveI := pullbackUnitInnerBulletIsoOver g pY aY aYOver T s
    (((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T t ⋙
      atTest(aY, T))).obj z)
  haveI := pullbackUnitInnerBulletIsoOver g pY aY aYOver T t z
  have hOverC := pullbackUnitInnerBulletOverRaw g pY aY aYOver T r ((component T s t z).hom)
  apply (cancel_mono (over(T, r,
      (((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T s ⋙ atTest(aY, T))).obj
        (((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T t ⋙
          atTest(aY, T))).obj z))) ≫ over(T, s,
      (((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T t ⋙
        atTest(aY, T))).obj z)) ≫ over(T, t, z))).mp
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp]
  exact pullbackAssocCoherencePentagonSndGenAbstract hOverC (hCompOver T s t z) (hCompOver T r (s * t) z)
    (hCompOver T r s
      (((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T t ⋙
        atTest(aY, T))).obj z))
    (hCompOver T (r * s) t z)
    (pullbackUnitInnerBulletEqOver g pY aY aYOver T (mul_assoc r s t).symm z)

set_option backward.isDefEq.respectTransparency false in
/-- The associativity pentagon for the pulled-back action. -/
@[blueprint "pointed_contracting_a1_action_pullback_pentagon_bullet"]
theorem pullbackPentagonBullet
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
    coherentAssocPentagon Y (twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY aY assocIso := by
  intro mProj component hCompOver hCompFirst assocIso hApp T
  have assembleC {C B : Cat.{u, u + 1}}
      (n : Γ(T, ⊤) → C ⥤ B) (act : B ⥤ C)
      (a : ∀ s t : Γ(T, ⊤), n (s * t) ⋙ act ≅ (n t ⋙ act) ⋙ (n s ⋙ act))
      (c : ∀ (s t : Γ(T, ⊤)) (w : C),
        (n (s * t) ⋙ act).obj w ≅ ((n t ⋙ act) ⋙ (n s ⋙ act)).obj w)
      (ha : ∀ (s t : Γ(T, ⊤)) (w : C), (a s t).hom.app w = (c s t w).hom)
      (hComp : ∀ (r s t : Γ(T, ⊤)) (z : C),
        (c r (s * t) z).hom ≫ (n r ⋙ act).map ((c s t z).hom) =
        eqToHom (congrArg (fun q => (n q ⋙ act).obj z) (mul_assoc r s t).symm) ≫
          (c (r * s) t z).hom ≫ (c r s ((n t ⋙ act).obj z)).hom) :
      actionFunctorPentagon (fun s => n s ⋙ act) a := by
    refine actionFunctorPentagon_intro fun r s t z => ?_
    rw [ha r (s * t) z, ha s t z, ha (r * s) t z, ha r s]
    exact hComp r s t z
  exact assembleC (C := fibre((twoFibreProductStack q g), T))
    (B := (actionDomain Y (twoFibreProductStack q g)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY).obj ⟨op T⟩)
    (scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T) atTest(aY, T)
    (assocIso T) (component T) (hApp T)
    (fun r s t z => CategoryTheory.Limits.CategoricalPullback.hom_ext
      (pullbackPentagonFst A g pY aY mProj component hCompFirst T r s t z)
      (pullbackPentagonBulletSnd g pY aY aYOver component hCompOver T r s t z))

end HodgeAtoms.Cones
