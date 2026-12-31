module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_pointwise_unit_public.pullbackPointwiseUnit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_pointwise_assoc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_pointwise_assoc_components
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_pointwise_assoc_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_pointwise_assoc_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_pointwise_zero

@[expose] public noncomputable section

open CategoryTheory Limits Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack CategoricalPullback
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

set_option quotPrecheck false
local notation "atTest(" f ", " T ")" => ((f).app ⟨op T⟩).toFunctor
local notation "fibre(" X ", " T ")" => (X).toSchPseudofunctor.obj ⟨op T⟩

local notation "restriction(" F ", " f ")" => ((F).map (f).op.toLoc).toFunctor
set_option hygiene false in
local notation "over(" T ", " s ", " w ")" =>
  scalarOverAt (S := S) (X := Y) (Z := W) qY pY maps.2.1 maps.2.2 T s w

/-- The pulled-back zero comparison and its coherence, as needed by the assembly. -/
private theorem pullbackIsosZeroPart {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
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
    ∀ (eProj : maps.1.1 ≫ first ≅ g ≫ A.zeroSection)
      (mProj : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
        m T s ⋙ atTest(first, T) ≅ atTest(first, T) ⋙ A.m T s),
    (hZero : ∀ (T : Scheme.{u}) (y : fibre(Y, T)),
      let e := atTest(maps.1.1, T).obj y
      let η := (eProj.hom.as.app ⟨op T⟩).toNatTrans.app y
      atTest(q, T).map η ≫
        (A.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app (atTest(g, T).obj y) =
      e.iso.hom ≫ atTest(g, T).map ((maps.1.2.hom.as.app ⟨op T⟩).toNatTrans.app y)) →
    (hMultZero : ∀ (T : Scheme.{u}) (w : fibre(W, T)),
      atTest(q, T).map ((mProj T 0).hom.app w) ≫
        scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over T 0 w.fst ≫ w.iso.hom =
      ((m T 0).obj w).iso.hom ≫ atTest(g, T).map (over(T, 0, w))) →
    ∃ (zeroIso : ∀ (T : Scheme.{u}),
        m T 0 ≅ atTest(qY, T) ⋙ atTest(maps.1.1, T)),
      (coherentZeroOver Y W qY pY maps.1.1 maps.1.2 maps.2.1 maps.2.2 zeroIso) ∧
      (∀ (T : Scheme.{u}) (w : fibre(W, T)),
        atTest(first, T).map ((zeroIso T).hom.app w) ≫
          (eProj.hom.as.app ⟨op T⟩).toNatTrans.app w.snd =
        (mProj T 0).hom.app w ≫ (A.zeroIso T).hom.app w.fst ≫
          atTest(A.zeroSection, T).map w.iso.hom) := by
  intro W qY maps first m eProj mProj hZero hMultZero
  exact A.pullbackPointwiseZero g pY gOver maps rfl eProj mProj hZero hMultZero

/-- The pulled-back multiplication comparison is a 2-cell over `Y`. -/
private theorem pullbackIsosAssocMulOver {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (gOver : g ≫ p ≅ pY) :
    let W := twoFibreProductStack q g
    let qY := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g
    let maps := A.pullbackMaps g pY gOver
    let m := fun (T : Scheme.{u}) (s : Γ(T, ⊤)) =>
      scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙ atTest(maps.2.1, T)
    ∀ (assocIso : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)), m T (s * t) ≅ m T t ⋙ m T s),
    (∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (z : fibre(W, T)),
      atTest(qY, T).map ((assocIso T s t).hom.app z) ≫
        over(T, s, (m T t).obj z) ≫ over(T, t, z) = over(T, s * t, z)) →
    coherentMulOver Y W qY pY maps.2.1 maps.2.2 assocIso := by
  intro W qY maps m assocIso hMulOver
  exact hMulOver

/-- The unit triangle for the outer scalar, for the pulled-back comparison. -/
private theorem pullbackIsosAssocOuter {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (gOver : g ≫ p ≅ pY) :
    let W := twoFibreProductStack q g
    let qY := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g
    let maps := A.pullbackMaps g pY gOver
    let m := fun (T : Scheme.{u}) (s : Γ(T, ⊤)) =>
      scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙ atTest(maps.2.1, T)
    ∀ (unitIso : ∀ (T : Scheme.{u}), 𝟭 (fibre(W, T)) ≅ m T 1)
      (assocIso : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)), m T (s * t) ≅ m T t ⋙ m T s),
    (∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (z : fibre(W, T)),
      (assocIso T 1 s).hom.app z ≫ (unitIso T).inv.app ((m T s).obj z) =
      eqToHom (congrArg (fun c => (m T c).obj z) (one_mul s))) →
    coherentUnitTriangleOuter Y W qY pY maps.2.1 unitIso assocIso := by
  intro W qY maps m unitIso assocIso hOuter
  exact hOuter

/-- The unit triangle for the inner scalar, for the pulled-back comparison. -/
private theorem pullbackIsosAssocInner {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (gOver : g ≫ p ≅ pY) :
    let W := twoFibreProductStack q g
    let qY := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g
    let maps := A.pullbackMaps g pY gOver
    let m := fun (T : Scheme.{u}) (s : Γ(T, ⊤)) =>
      scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙ atTest(maps.2.1, T)
    ∀ (unitIso : ∀ (T : Scheme.{u}), 𝟭 (fibre(W, T)) ≅ m T 1)
      (assocIso : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)), m T (s * t) ≅ m T t ⋙ m T s),
    (∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (z : fibre(W, T)),
      (assocIso T s 1).hom.app z ≫
        (m T s).map ((unitIso T).inv.app z) =
      eqToHom (congrArg (fun c => (m T c).obj z) (mul_one s))) →
    coherentUnitTriangleInner Y W qY pY maps.2.1 unitIso assocIso := by
  intro W qY maps m unitIso assocIso hInner
  exact hInner

/-- Build `coherentAssocPentagon` from its component pentagon equations for an arbitrary
stack morphism and action, isolating the `scalarSectionOnTest` conversion from concrete
pullback definitions. -/
private theorem pullbackIsosAssocPentAbstract {S : Scheme.{u}} {Y W : StackInGroupoids.{u}}
    (qY : StackInGroupoids.Hom W Y)
    (pY : StackInGroupoids.Hom Y (schemeStack S))
    (act : actionDomain Y W qY pY ⟶ W.toSchPseudofunctor) :
    let m := fun (T : Scheme.{u}) (s : Γ(T, ⊤)) =>
      scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙ atTest(act, T)
    ∀ (assocIso : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)),
        (scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T (s * t) ⋙ atTest(act, T)) ≅
        ((scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T t ⋙ atTest(act, T)) ⋙
          (scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙ atTest(act, T)))),
    (∀ (T : Scheme.{u}) (r s t : Γ(T, ⊤)) (z : fibre(W, T)),
      (assocIso T r (s * t)).hom.app z ≫
        (m T r).map ((assocIso T s t).hom.app z) =
      eqToHom (congrArg (fun c => (m T c).obj z) (mul_assoc r s t).symm) ≫
        (assocIso T (r * s) t).hom.app z ≫
          (assocIso T r s).hom.app ((m T t).obj z)) →
    coherentAssocPentagon Y W qY pY act assocIso := fun assocIso hPent T => by
  have aux (sec : Γ(T, ⊤) → fibre(W, T) ⥤ (actionDomain Y W qY pY).obj ⟨op T⟩)
      (a : ∀ s t : Γ(T, ⊤),
        sec (s * t) ⋙ atTest(act, T) ≅
          (sec t ⋙ atTest(act, T)) ⋙ (sec s ⋙ atTest(act, T)))
      (ha : ∀ (r s t : Γ(T, ⊤)) (z : fibre(W, T)),
        (a r (s * t)).hom.app z ≫ (sec r ⋙ atTest(act, T)).map ((a s t).hom.app z) =
        eqToHom (congrArg (fun c => (sec c ⋙ atTest(act, T)).obj z) (mul_assoc r s t).symm) ≫
          (a (r * s) t).hom.app z ≫ (a r s).hom.app ((sec t ⋙ atTest(act, T)).obj z)) :
      actionFunctorPentagon (fun s => sec s ⋙ atTest(act, T)) a :=
    actionFunctorPentagon_intro ha
  exact aux (scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T) (assocIso T) (hPent T)

/-- The associativity pentagon for the pulled-back comparison. -/
private theorem pullbackIsosAssocPent {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (gOver : g ≫ p ≅ pY) :
    let W := twoFibreProductStack q g
    let qY := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g
    let maps := A.pullbackMaps g pY gOver
    let m := fun (T : Scheme.{u}) (s : Γ(T, ⊤)) =>
      scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙ atTest(maps.2.1, T)
    ∀ (assocIso : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)),
        (scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T (s * t) ⋙ atTest(maps.2.1, T)) ≅
        ((scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T t ⋙ atTest(maps.2.1, T)) ⋙
          (scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙ atTest(maps.2.1, T)))),
    (∀ (T : Scheme.{u}) (r s t : Γ(T, ⊤)) (z : fibre(W, T)),
      (assocIso T r (s * t)).hom.app z ≫
        (m T r).map ((assocIso T s t).hom.app z) =
      eqToHom (congrArg (fun c => (m T c).obj z) (mul_assoc r s t).symm) ≫
        (assocIso T (r * s) t).hom.app z ≫
          (assocIso T r s).hom.app ((m T t).obj z)) →
    coherentAssocPentagon Y W qY pY maps.2.1 assocIso :=
  pullbackIsosAssocPentAbstract (W := twoFibreProductStack q g)
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY (A.pullbackMaps g pY gOver).2.1

/-- Repackage the pointwise multiplication comparison with the named coherence conditions. -/
private theorem pullbackIsosAssocPart {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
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
    ∀ (mProj : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
        m T s ⋙ atTest(first, T) ≅ atTest(first, T) ⋙ A.m T s),
    (hMult : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : fibre(W, T)),
      atTest(q, T).map ((mProj T s).hom.app w) ≫
        scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over T s w.fst ≫ w.iso.hom =
      ((m T s).obj w).iso.hom ≫ atTest(g, T).map (over(T, s, w))) →
    let unitIso :=
      PointedContractingA1Action.pullbackPointwiseUnit A g pY gOver maps rfl mProj hMult
    ∀ (_hUnit : coherentUnitOver Y W qY pY maps.2.1 maps.2.2 unitIso)
      (_hUnitProj : ∀ (T : Scheme.{u}) (w : fibre(W, T)),
        atTest(first, T).map ((unitIso T).hom.app w) ≫ (mProj T 1).hom.app w =
          (A.unitIso T).hom.app w.fst),
      ∃ (assocIso : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)),
          m T (s * t) ≅ m T t ⋙ m T s),
        (coherentMulOver Y W qY pY maps.2.1 maps.2.2 assocIso) ∧
        (coherentUnitTriangleOuter Y W qY pY maps.2.1 unitIso assocIso) ∧
        (coherentUnitTriangleInner Y W qY pY maps.2.1 unitIso assocIso) ∧
        (coherentAssocPentagon Y W qY pY maps.2.1 assocIso) ∧
        (∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre(W, T)),
          (mProj T (s * t)).hom.app w ≫ (A.assocIso T s t).hom.app w.fst =
          atTest(first, T).map ((assocIso T s t).hom.app w) ≫
            (mProj T s).hom.app ((m T t).obj w) ≫
              (A.m T s).map ((mProj T t).hom.app w)) := by
  intro W qY maps first m mProj hMult unitIso hUnit hUnitProj
  exact A.pullbackPointwiseAssoc g pY gOver maps rfl mProj hMult unitIso hUnit hUnitProj

/-- The pulled-back multiplication comparison with its coherence, with the chosen
maps and unit comparison kept abstract. This keeps the public assembly a
syntactic instantiation, so the kernel need not unfold the chosen maps. -/
private theorem pullbackIsosAssocAbstract {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (gOver : g ≫ p ≅ pY) :
    let W := twoFibreProductStack q g
    let qY := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g
    let D := actionDomain Y W qY pY
    let line := HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)
    let proj := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} line pY) qY
    let first := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g
    ∀ (maps : (Σ e : Y.toSchPseudofunctor ⟶ W.toSchPseudofunctor,
          e ≫ qY ≅ 𝟙 Y.toSchPseudofunctor) ×
        (Σ mm : D ⟶ W.toSchPseudofunctor, mm ≫ qY ≅ proj ≫ qY))
      (hMaps : maps = A.pullbackMaps g pY gOver)
      (mProj : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
        (scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙ atTest(maps.2.1, T)) ⋙
          atTest(first, T) ≅ atTest(first, T) ⋙ A.m T s)
      (hMult : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : fibre(W, T)),
        atTest(q, T).map ((mProj T s).hom.app w) ≫
          scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over T s w.fst ≫ w.iso.hom =
        (((scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙
          atTest(maps.2.1, T)).obj w).iso.hom ≫ atTest(g, T).map (over(T, s, w))))
      (unitIso : ∀ (T : Scheme.{u}), 𝟭 (fibre(W, T)) ≅
        (scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T 1 ⋙ atTest(maps.2.1, T)))
      (hUnit : coherentUnitOver Y W qY pY maps.2.1 maps.2.2 unitIso)
      (hUnitProj : ∀ (T : Scheme.{u}) (w : fibre(W, T)),
        atTest(first, T).map ((unitIso T).hom.app w) ≫ (mProj T 1).hom.app w =
          (A.unitIso T).hom.app w.fst),
      ∃ (assocIso : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)),
          (scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T (s * t) ⋙
            atTest(maps.2.1, T)) ≅
          (scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T t ⋙ atTest(maps.2.1, T)) ⋙
            (scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙ atTest(maps.2.1, T))),
        (coherentMulOver Y W qY pY maps.2.1 maps.2.2 assocIso) ∧
        (coherentUnitTriangleOuter Y W qY pY maps.2.1 unitIso assocIso) ∧
        (coherentUnitTriangleInner Y W qY pY maps.2.1 unitIso assocIso) ∧
        (coherentAssocPentagon Y W qY pY maps.2.1 assocIso) ∧
        (∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre(W, T)),
          (mProj T (s * t)).hom.app w ≫ (A.assocIso T s t).hom.app w.fst =
          atTest(first, T).map ((assocIso T s t).hom.app w) ≫
            (mProj T s).hom.app
              ((scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T t ⋙
                atTest(maps.2.1, T)).obj w) ≫
              (A.m T s).map ((mProj T t).hom.app w)) := by
  intro W qY _D _line _proj _first maps hMaps mProj hMult unitIso hUnit hUnitProj
  exact A.pullbackPointwiseAssoc g pY gOver maps hMaps mProj hMult unitIso hUnit hUnitProj

/-- The pulled-back zero comparison with its coherence, with the chosen maps kept
abstract. -/
private theorem pullbackIsosZeroAbstract {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (gOver : g ≫ p ≅ pY) :
    let W := twoFibreProductStack q g
    let qY := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g
    let D := actionDomain Y W qY pY
    let line := HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)
    let proj := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} line pY) qY
    let first := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g
    ∀ (maps : (Σ e : Y.toSchPseudofunctor ⟶ W.toSchPseudofunctor,
          e ≫ qY ≅ 𝟙 Y.toSchPseudofunctor) ×
        (Σ mm : D ⟶ W.toSchPseudofunctor, mm ≫ qY ≅ proj ≫ qY))
      (hMaps : maps = A.pullbackMaps g pY gOver)
      (eProj : maps.1.1 ≫ first ≅ g ≫ A.zeroSection)
      (mProj : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
        (scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙ atTest(maps.2.1, T)) ⋙
          atTest(first, T) ≅ atTest(first, T) ⋙ A.m T s)
      (hZero : ∀ (T : Scheme.{u}) (y : fibre(Y, T)),
        let e := atTest(maps.1.1, T).obj y
        let η := (eProj.hom.as.app ⟨op T⟩).toNatTrans.app y
        atTest(q, T).map η ≫
          (A.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app (atTest(g, T).obj y) =
        e.iso.hom ≫ atTest(g, T).map ((maps.1.2.hom.as.app ⟨op T⟩).toNatTrans.app y))
      (hMultZero : ∀ (T : Scheme.{u}) (w : fibre(W, T)),
        atTest(q, T).map ((mProj T 0).hom.app w) ≫
          scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over T 0 w.fst ≫ w.iso.hom =
        (((scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T 0 ⋙
          atTest(maps.2.1, T)).obj w).iso.hom ≫ atTest(g, T).map (over(T, 0, w)))),
      ∃ (zeroIso : ∀ (T : Scheme.{u}),
          (scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T 0 ⋙ atTest(maps.2.1, T)) ≅
            atTest(qY, T) ⋙ atTest(maps.1.1, T)),
        (coherentZeroOver Y W qY pY maps.1.1 maps.1.2 maps.2.1 maps.2.2 zeroIso) ∧
        (∀ (T : Scheme.{u}) (w : fibre(W, T)),
          atTest(first, T).map ((zeroIso T).hom.app w) ≫
            (eProj.hom.as.app ⟨op T⟩).toNatTrans.app w.snd =
          (mProj T 0).hom.app w ≫ (A.zeroIso T).hom.app w.fst ≫
            atTest(A.zeroSection, T).map w.iso.hom) := by
  intro W qY _D _line _proj _first maps hMaps eProj mProj hZero hMultZero
  obtain ⟨zeroIso, hZeroOver, hZeroFinal⟩ :=
    A.pullbackPointwiseZero g pY gOver maps hMaps eProj mProj hZero hMultZero
  exact ⟨zeroIso, hZeroOver, hZeroFinal⟩

set_option backward.isDefEq.respectTransparency false in
/-- Assemble the pullback comparisons and their coherence. -/
@[blueprint "pointed_contracting_a1_action_pullback_pointwise_isos_assembly"]
theorem PointedContractingA1Action.pullbackPointwiseIsosAssembly {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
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
    ∀ (eProj : maps.1.1 ≫ first ≅ g ≫ A.zeroSection)
      (mProj : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
        m T s ⋙ atTest(first, T) ≅ atTest(first, T) ⋙ A.m T s),
    (hZero : ∀ (T : Scheme.{u}) (y : fibre(Y, T)),
      let e := atTest(maps.1.1, T).obj y
      let η := (eProj.hom.as.app ⟨op T⟩).toNatTrans.app y
      atTest(q, T).map η ≫
        (A.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app (atTest(g, T).obj y) =
      e.iso.hom ≫ atTest(g, T).map ((maps.1.2.hom.as.app ⟨op T⟩).toNatTrans.app y)) →
    (hMult : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : fibre(W, T)),
      atTest(q, T).map ((mProj T s).hom.app w) ≫
        scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over T s w.fst ≫ w.iso.hom =
      ((m T s).obj w).iso.hom ≫ atTest(g, T).map (over(T, s, w))) →
    let unitIso :=
      PointedContractingA1Action.pullbackPointwiseUnit A g pY gOver maps rfl mProj hMult
    ∀ (hUnit : coherentUnitOver Y W qY pY maps.2.1 maps.2.2 unitIso)
      (hUnitProj : ∀ (T : Scheme.{u}) (w : fibre(W, T)),
        atTest(first, T).map ((unitIso T).hom.app w) ≫ (mProj T 1).hom.app w =
          (A.unitIso T).hom.app w.fst),
      (coherentUnitOver Y W qY pY maps.2.1 maps.2.2 unitIso) ∧
      (∀ (T : Scheme.{u}) (w : fibre(W, T)),
        atTest(first, T).map ((unitIso T).hom.app w) ≫ (mProj T 1).hom.app w =
          (A.unitIso T).hom.app w.fst) ∧
      (∃ (zeroIso : ∀ (T : Scheme.{u}),
          m T 0 ≅ atTest(qY, T) ⋙ atTest(maps.1.1, T)),
        (coherentZeroOver Y W qY pY maps.1.1 maps.1.2 maps.2.1 maps.2.2 zeroIso) ∧
        (∀ (T : Scheme.{u}) (w : fibre(W, T)),
          atTest(first, T).map ((zeroIso T).hom.app w) ≫
            (eProj.hom.as.app ⟨op T⟩).toNatTrans.app w.snd =
          (mProj T 0).hom.app w ≫ (A.zeroIso T).hom.app w.fst ≫
            atTest(A.zeroSection, T).map w.iso.hom)) ∧
      (∃ (assocIso : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)),
          m T (s * t) ≅ m T t ⋙ m T s),
        (coherentMulOver Y W qY pY maps.2.1 maps.2.2 assocIso) ∧
        (coherentUnitTriangleOuter Y W qY pY maps.2.1 unitIso assocIso) ∧
        (coherentUnitTriangleInner Y W qY pY maps.2.1 unitIso assocIso) ∧
        (coherentAssocPentagon Y W qY pY maps.2.1 assocIso) ∧
        (∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre(W, T)),
          (mProj T (s * t)).hom.app w ≫ (A.assocIso T s t).hom.app w.fst =
          atTest(first, T).map ((assocIso T s t).hom.app w) ≫
            (mProj T s).hom.app ((m T t).obj w) ≫
              (A.m T s).map ((mProj T t).hom.app w))) := by
  exact fun eProj mProj hZero hMult hUnit hUnitProj =>
    ⟨hUnit, hUnitProj,
      pullbackIsosZeroAbstract A g pY gOver _ rfl eProj mProj hZero
        (fun T w => hMult T 0 w),
      pullbackIsosAssocAbstract A g pY gOver _ rfl mProj hMult _ hUnit hUnitProj⟩

end HodgeAtoms.Cones
