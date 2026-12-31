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
  scalarOverAt (S := S) (X := Y) (Z := W) qY pY maps.2.1 maps.2.2 T s w

set_option backward.isDefEq.respectTransparency false in
/-- Objectwise multiplication comparison for the pulled-back action, before naturality is imposed. -/
@[blueprint "pointed_contracting_a1_action_pullback_pointwise_assoc_components"]
theorem PointedContractingA1Action.pullbackPointwiseAssocComponents
    {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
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
    let proj := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} line pY) qY
    let maps := A.pullbackMaps g pY gOver
    let first := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g
    let m := fun (T : Scheme.{u}) (s : Γ(T, ⊤)) =>
      scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙ atTest(maps.2.1, T)
    ∀ (mProj : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
        m T s ⋙ atTest(first, T) ≅ atTest(first, T) ⋙ A.m T s),
    (∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : fibre(W, T)),
      atTest(q, T).map ((mProj T s).hom.app w) ≫
        scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over T s w.fst ≫ w.iso.hom =
      ((m T s).obj w).iso.hom ≫ atTest(g, T).map (over(T, s, w))) →
    ∃ (component : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre(W, T)),
        (m T (s * t)).obj w ≅ ((m T t) ⋙ (m T s)).obj w),
      (∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (z : fibre(W, T)),
        atTest(qY, T).map ((component T s t z).hom) ≫
          over(T, s, (m T t).obj z) ≫ over(T, t, z) = over(T, s * t, z)) ∧
      (∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre(W, T)),
        atTest(first, T).map ((component T s t w).hom) ≫
          (mProj T s).hom.app ((m T t).obj w) ≫
          (A.m T s).map ((mProj T t).hom.app w) =
          (mProj T (s * t)).hom.app w ≫ (A.assocIso T s t).hom.app w.fst) := by
  intro W qY _ line _ maps first m mProj hMult
  refine ⟨fun T s t w => CategoricalPullback.mkIso
    (((mProj T (s * t)).app w) ≪≫ ((A.assocIso T s t).app w.fst) ≪≫
      (((A.m T s).mapIso ((mProj T t).app w)).symm) ≪≫
        (((mProj T s).app ((m T t).obj w)).symm))
    ((asIso (over(T, s * t, w))) ≪≫
      (((asIso (over(T, s, (m T t).obj w))) ≪≫ (asIso (over(T, t, w)))).symm))
    ?_, ?_, ?_⟩
  · -- glue compatibility
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
      Functor.mapIso_inv, asIso_hom]
    have hGlueS : (atTest(q, T)).map ((mProj T s).hom.app ((m T t).obj w)) ≫
          scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over T s
            ((m T t).obj w).fst ≫ ((m T t).obj w).iso.hom =
        (((m T t ⋙ m T s).obj w).iso.hom) ≫
          (atTest(g, T)).map (over(T, s, (m T t).obj w)) :=
      hMult T s ((m T t).obj w)
    have hGlueT : (atTest(q, T)).map ((mProj T t).hom.app w) ≫
          scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over T t w.fst ≫
            w.iso.hom =
        ((m T t).obj w).iso.hom ≫ (atTest(g, T)).map (over(T, t, w)) :=
      hMult T t w
    have hGlueST : (atTest(q, T)).map ((mProj T (s * t)).hom.app w) ≫
          scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over T (s * t) w.fst ≫
            w.iso.hom =
        ((m T (s * t)).obj w).iso.hom ≫ (atTest(g, T)).map (over(T, s * t, w)) :=
      hMult T (s * t) w
    have hCohMul : (atTest(q, T)).map ((A.assocIso T s t).hom.app w.fst) ≫
          scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over T s
            ((A.m T t).obj w.fst) ≫
            scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over T t w.fst =
        scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over T (s * t) w.fst :=
      A.coherence.2.2.1 T s t w.fst
    have hNatOz : (atTest(q, T)).map ((A.m T s).map ((mProj T t).hom.app w)) ≫
          scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over T s
            ((A.m T t).obj w.fst) =
        scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over T s
            ((m T t).obj w).fst ≫
          (atTest(q, T)).map ((mProj T t).hom.app w) :=
      (A.action_over.hom.as.app ⟨op T⟩).toNatTrans.naturality
        ((scalarSectionOnTest q p T s).map ((mProj T t).hom.app w))
    have hInvS : ((mProj T s).inv.app ((m T t).obj w)) ≫
        ((mProj T s).hom.app ((m T t).obj w)) = 𝟙 _ := by
      simp
    have hMapInvS : (atTest(q, T)).map ((mProj T s).inv.app ((m T t).obj w)) ≫
        (atTest(q, T)).map ((mProj T s).hom.app ((m T t).obj w)) = 𝟙 _ := by
      simp [← Functor.map_comp, hInvS]
    have hInvMT : ((mProj T t).inv.app w) ≫ ((mProj T t).hom.app w) = 𝟙 _ := by
      simp
    have hMapInvMT : (atTest(q, T)).map ((A.m T s).map ((mProj T t).inv.app w)) ≫
        (atTest(q, T)).map ((A.m T s).map ((mProj T t).hom.app w)) = 𝟙 _ := by
      simp [← Functor.map_comp, hInvMT]
    have hInvX : (((asIso (over(T, s, (m T t).obj w))) ≪≫
          (asIso (over(T, t, w)))).inv) ≫
        (over(T, s, (m T t).obj w) ≫ over(T, t, w)) = 𝟙 _ :=
      Iso.inv_hom_id _
    apply (cancel_mono ((atTest(g, T)).map (over(T, s, (m T t).obj w) ≫ over(T, t, w)))).1
    calc (((atTest(q, T)).map ((mProj T (s * t)).hom.app w ≫ (A.assocIso T s t).hom.app w.fst ≫ (A.m T s).map ((mProj T t).inv.app w) ≫ (mProj T s).inv.app ((m T t).obj w)) ≫ (((m T t ⋙ m T s).obj w).iso.hom)) ≫
          (atTest(g, T)).map (over(T, s, (m T t).obj w) ≫ over(T, t, w)))
        = (atTest(q, T)).map ((mProj T (s * t)).hom.app w ≫ (A.assocIso T s t).hom.app w.fst ≫ (A.m T s).map ((mProj T t).inv.app w) ≫ (mProj T s).inv.app ((m T t).obj w)) ≫
            ((((m T t ⋙ m T s).obj w).iso.hom) ≫ ((atTest(g, T)).map (over(T, s, (m T t).obj w)) ≫ (atTest(g, T)).map (over(T, t, w)))) := by
          simp only [Category.assoc, Functor.map_comp]
      _ = (atTest(q, T)).map ((mProj T (s * t)).hom.app w ≫ (A.assocIso T s t).hom.app w.fst ≫ (A.m T s).map ((mProj T t).inv.app w) ≫ (mProj T s).inv.app ((m T t).obj w)) ≫
            (((((m T t ⋙ m T s).obj w).iso.hom) ≫ (atTest(g, T)).map (over(T, s, (m T t).obj w))) ≫ (atTest(g, T)).map (over(T, t, w))) := by
          rw [← Category.assoc (((m T t ⋙ m T s).obj w).iso.hom) ((atTest(g, T)).map (over(T, s, (m T t).obj w))) ((atTest(g, T)).map (over(T, t, w)))]
      _ = (atTest(q, T)).map ((mProj T (s * t)).hom.app w ≫ (A.assocIso T s t).hom.app w.fst ≫ (A.m T s).map ((mProj T t).inv.app w) ≫ (mProj T s).inv.app ((m T t).obj w)) ≫
            (((atTest(q, T)).map ((mProj T s).hom.app ((m T t).obj w)) ≫ scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over T s ((m T t).obj w).fst ≫ ((m T t).obj w).iso.hom) ≫ (atTest(g, T)).map (over(T, t, w))) := by
          rw [← hGlueS]
      _ = (atTest(q, T)).map ((mProj T (s * t)).hom.app w ≫ (A.assocIso T s t).hom.app w.fst ≫ (A.m T s).map ((mProj T t).inv.app w) ≫ (mProj T s).inv.app ((m T t).obj w)) ≫
            ((atTest(q, T)).map ((mProj T s).hom.app ((m T t).obj w)) ≫ (scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over T s ((m T t).obj w).fst ≫ (((m T t).obj w).iso.hom ≫ (atTest(g, T)).map (over(T, t, w))))) := by
          simp only [Category.assoc]
      _ = (atTest(q, T)).map ((mProj T (s * t)).hom.app w ≫ (A.assocIso T s t).hom.app w.fst ≫ (A.m T s).map ((mProj T t).inv.app w) ≫ (mProj T s).inv.app ((m T t).obj w)) ≫
            ((atTest(q, T)).map ((mProj T s).hom.app ((m T t).obj w)) ≫ (scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over T s ((m T t).obj w).fst ≫ ((atTest(q, T)).map ((mProj T t).hom.app w) ≫ scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over T t w.fst ≫ w.iso.hom))) := by
          rw [← hGlueT]
      _ = (atTest(q, T)).map ((mProj T (s * t)).hom.app w ≫ (A.assocIso T s t).hom.app w.fst ≫ (A.m T s).map ((mProj T t).inv.app w) ≫ (mProj T s).inv.app ((m T t).obj w)) ≫
            ((atTest(q, T)).map ((mProj T s).hom.app ((m T t).obj w)) ≫ ((scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over T s ((m T t).obj w).fst ≫ (atTest(q, T)).map ((mProj T t).hom.app w)) ≫ (scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over T t w.fst ≫ w.iso.hom))) := by
          simp only [Category.assoc]
      _ = (atTest(q, T)).map ((mProj T (s * t)).hom.app w ≫ (A.assocIso T s t).hom.app w.fst ≫ (A.m T s).map ((mProj T t).inv.app w) ≫ (mProj T s).inv.app ((m T t).obj w)) ≫
            ((atTest(q, T)).map ((mProj T s).hom.app ((m T t).obj w)) ≫ (((atTest(q, T)).map ((A.m T s).map ((mProj T t).hom.app w)) ≫ scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over T s ((A.m T t).obj w.fst)) ≫ (scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over T t w.fst ≫ w.iso.hom))) := by
          rw [← hNatOz]
      _ = (atTest(q, T)).map ((mProj T (s * t)).hom.app w) ≫ ((atTest(q, T)).map ((A.assocIso T s t).hom.app w.fst) ≫ ((atTest(q, T)).map ((A.m T s).map ((mProj T t).inv.app w)) ≫ (((atTest(q, T)).map ((mProj T s).inv.app ((m T t).obj w)) ≫ (atTest(q, T)).map ((mProj T s).hom.app ((m T t).obj w))) ≫ (((atTest(q, T)).map ((A.m T s).map ((mProj T t).hom.app w)) ≫ scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over T s ((A.m T t).obj w.fst)) ≫ (scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over T t w.fst ≫ w.iso.hom))))) := by
          simp only [Functor.map_comp, Category.assoc]
      _ = (atTest(q, T)).map ((mProj T (s * t)).hom.app w) ≫ ((atTest(q, T)).map ((A.assocIso T s t).hom.app w.fst) ≫ ((atTest(q, T)).map ((A.m T s).map ((mProj T t).inv.app w)) ≫ (((atTest(q, T)).map ((A.m T s).map ((mProj T t).hom.app w)) ≫ scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over T s ((A.m T t).obj w.fst)) ≫ (scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over T t w.fst ≫ w.iso.hom)))) := by
          rw [hMapInvS]
          exact congrArg (fun x => (atTest(q, T)).map ((mProj T (s * t)).hom.app w) ≫
            ((atTest(q, T)).map ((A.assocIso T s t).hom.app w.fst) ≫
              ((atTest(q, T)).map ((A.m T s).map ((mProj T t).inv.app w)) ≫ x)))
            (Category.id_comp _)
      _ = (atTest(q, T)).map ((mProj T (s * t)).hom.app w) ≫ ((atTest(q, T)).map ((A.assocIso T s t).hom.app w.fst) ≫ (((atTest(q, T)).map ((A.m T s).map ((mProj T t).inv.app w)) ≫ (atTest(q, T)).map ((A.m T s).map ((mProj T t).hom.app w))) ≫ (scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over T s ((A.m T t).obj w.fst) ≫ (scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over T t w.fst ≫ w.iso.hom)))) := by
          simp only [Category.assoc]
      _ = (atTest(q, T)).map ((mProj T (s * t)).hom.app w) ≫ ((atTest(q, T)).map ((A.assocIso T s t).hom.app w.fst) ≫ (scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over T s ((A.m T t).obj w.fst) ≫ (scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over T t w.fst ≫ w.iso.hom))) := by
          rw [hMapInvMT]
          exact congrArg (fun x => (atTest(q, T)).map ((mProj T (s * t)).hom.app w) ≫
            ((atTest(q, T)).map ((A.assocIso T s t).hom.app w.fst) ≫ x)) (Category.id_comp _)
      _ = (atTest(q, T)).map ((mProj T (s * t)).hom.app w) ≫ (((atTest(q, T)).map ((A.assocIso T s t).hom.app w.fst) ≫ (scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over T s ((A.m T t).obj w.fst) ≫ scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over T t w.fst)) ≫ w.iso.hom) := by
          simp only [Category.assoc]
      _ = (atTest(q, T)).map ((mProj T (s * t)).hom.app w) ≫ (scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over T (s * t) w.fst ≫ w.iso.hom) := by
          rw [hCohMul]
      _ = ((m T (s * t)).obj w).iso.hom ≫ (atTest(g, T)).map (over(T, s * t, w)) := by
          rw [hGlueST]
      _ = (((m T (s * t)).obj w).iso.hom ≫ (atTest(g, T)).map (over(T, s * t, w) ≫ ((asIso (over(T, s, (m T t).obj w))) ≪≫ (asIso (over(T, t, w)))).inv)) ≫
            (atTest(g, T)).map (over(T, s, (m T t).obj w) ≫ over(T, t, w)) := by
          rw [Category.assoc, ← Functor.map_comp,
            Category.assoc (over(T, s * t, w)) ((asIso (over(T, s, (m T t).obj w))) ≪≫ (asIso (over(T, t, w)))).inv
              (over(T, s, (m T t).obj w) ≫ over(T, t, w)),
            hInvX, Category.comp_id]
  · intro T s t z
    simp [Category.assoc, qY, TauCeti.Stack.twoFiberProduct.snd,
      CategoricalPullback.mkIso_hom_snd, Iso.trans_hom, Iso.symm_hom]
  · intro T s t w
    simp [Category.assoc, first, TauCeti.Stack.twoFiberProduct.fst,
      CategoricalPullback.mkIso_hom_fst, Iso.trans_hom, Iso.symm_hom,
      Functor.mapIso_inv, ← Functor.map_comp]
    exact Category.comp_id _

end HodgeAtoms.Cones
