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
set_option hygiene false in
local notation "over(" T ", " s ", " w ")" =>
  scalarOverAt (S := S) (X := Y) (Z := W) qY pY maps.2.1 maps.2.2 T s w


set_option backward.isDefEq.respectTransparency false in
/-- The lifted unit comparison on the pulled-back test fibres, chosen with the original
unit comparison as its first component and the inverse base comparison as its second. -/
@[blueprint "pointed_contracting_a1_action_pullback_pointwise_unit"]
noncomputable def PointedContractingA1Action.pullbackPointwiseUnit {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (gOver : g ≫ p ≅ pY) :
    let W := twoFibreProductStack q g
    let qY := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g
    let D := actionDomain Y W qY pY
    let line := schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)
    let proj := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} line pY) qY
    ∀ (maps : (Σ e : Y.toSchPseudofunctor ⟶ W.toSchPseudofunctor,
          e ≫ qY ≅ 𝟙 Y.toSchPseudofunctor) ×
        (Σ m : D ⟶ W.toSchPseudofunctor, m ≫ qY ≅ proj ≫ qY)),
    ∀ (hMaps : maps = A.pullbackMaps g pY gOver),
    let first := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g
    let m := fun (T : Scheme.{u}) (s : Γ(T, ⊤)) =>
      scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙ atTest(maps.2.1, T)
    ∀ (mProj : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
        m T s ⋙ atTest(first, T) ≅ atTest(first, T) ⋙ A.m T s),
    ∀ (hMult : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : fibre(W, T)),
      atTest(q, T).map ((mProj T s).hom.app w) ≫
        scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over T s w.fst ≫ w.iso.hom =
      ((m T s).obj w).iso.hom ≫ atTest(g, T).map (over(T, s, w))),
    ∀ (T : Scheme.{u}), 𝟭 (fibre(W, T)) ≅ m T 1 := by
  intro W qY D line proj maps hMaps first m mProj hMult
  subst maps
  let maps := A.pullbackMaps g pY gOver
  let fstIso (T : Scheme.{u}) :
      (𝟭 (fibre(W, T)) ⋙ CategoricalPullback.π₁ (atTest(q, T)) (atTest(g, T))) ≅
        ((m T 1) ⋙ CategoricalPullback.π₁ (atTest(q, T)) (atTest(g, T))) :=
    (Functor.leftUnitor _).trans
      (((Functor.rightUnitor _).symm).trans
        ((Functor.isoWhiskerLeft _ (A.unitIso T)).trans (mProj T 1).symm))
  let sndIso (T : Scheme.{u}) :
      (𝟭 (fibre(W, T)) ⋙ CategoricalPullback.π₂ (atTest(q, T)) (atTest(g, T))) ≅
        ((m T 1) ⋙ CategoricalPullback.π₂ (atTest(q, T)) (atTest(g, T))) :=
    NatIso.ofComponents (fun w => (asIso (over(T, 1, w))).symm) (by
      intro w₁ w₂ f
      simp only [Iso.symm_hom, Functor.comp_map, Functor.id_map,
        CategoricalPullback.π₂_map]
      change
        f.snd ≫ (asIso (over(T, 1, w₂))).inv =
          (asIso (over(T, 1, w₁))).inv ≫ ((m T 1).map f).snd
      let o₁ := over(T, 1, w₁)
      let o₂ := over(T, 1, w₂)
      have hOverNat : ((m T 1).map f).snd ≫ o₂ = o₁ ≫ f.snd := by
        simpa [o₁, o₂, over, scalarOverAt, m, qY, TauCeti.Stack.twoFiberProduct.snd,
          scalarSectionOnTest,
          CategoricalPullback.π₂_map] using
          (maps.2.snd.hom.as.app ⟨op T⟩).toNatTrans.naturality
            ((scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T 1).map f)
      apply (cancel_epi o₁).1
      calc
        o₁ ≫ (f.snd ≫ (asIso o₂).inv) =
            (o₁ ≫ f.snd) ≫ (asIso o₂).inv := by simp [Category.assoc]
        _ = (((m T 1).map f).snd ≫ o₂) ≫ (asIso o₂).inv := by rw [← hOverNat]
        _ = ((m T 1).map f).snd := by simp [Category.assoc]
        _ = o₁ ≫ ((asIso o₁).inv ≫ ((m T 1).map f).snd) := by simp [Category.assoc])
  exact fun T => CategoricalPullback.mkNatIso (fstIso T) (sndIso T) (by
    ext w
    have hGlue : atTest(q, T).map ((fstIso T).hom.app w) ≫ ((m T 1).obj w).iso.hom =
        w.iso.hom ≫ atTest(g, T).map ((sndIso T).hom.app w) := by
      have efst : (fstIso T).hom.app w =
          (A.unitIso T).hom.app w.fst ≫ (mProj T 1).inv.app w := by
        simp [fstIso]
        rfl
      have esnd : (sndIso T).hom.app w = (asIso (over(T, 1, w))).inv := by
        simp [sndIso]
      rw [efst, esnd]
      have hUnit := A.coherence.1 T w.fst
      have hAction := hMult T 1 w
      change
        (atTest(q, T).map
          ((A.unitIso T).hom.app w.fst ≫ (mProj T 1).inv.app w) ≫
            ((m T 1).obj w).iso.hom) =
          w.iso.hom ≫ atTest(g, T).map ((asIso (over(T, 1, w))).inv)
      apply (cancel_mono (atTest(g, T).map (over(T, 1, w)))).1
      calc
        (atTest(q, T).map
            ((A.unitIso T).hom.app w.fst ≫ (mProj T 1).inv.app w) ≫
          ((m T 1).obj w).iso.hom) ≫ atTest(g, T).map (over(T, 1, w))
            = atTest(q, T).map ((A.unitIso T).hom.app w.fst) ≫
                atTest(q, T).map ((mProj T 1).inv.app w) ≫
                ((m T 1).obj w).iso.hom ≫ atTest(g, T).map (over(T, 1, w)) := by
                  simp [Functor.map_comp, Category.assoc]
        _ = atTest(q, T).map ((A.unitIso T).hom.app w.fst) ≫
              atTest(q, T).map ((mProj T 1).inv.app w) ≫
              atTest(q, T).map ((mProj T 1).hom.app w) ≫
              scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over T 1 w.fst ≫
              w.iso.hom := by
                rw [← hAction]
        _ = (w.iso.hom ≫ atTest(g, T).map ((asIso (over(T, 1, w))).inv)) ≫
              atTest(g, T).map (over(T, 1, w)) := by
              have hcancel :
                  atTest(q, T).map ((mProj T 1).inv.app w) ≫
                    atTest(q, T).map ((mProj T 1).hom.app w) = 𝟙 _ := by
                calc
                  _ = atTest(q, T).map
                      ((mProj T 1).inv.app w ≫ (mProj T 1).hom.app w) := by
                        rw [← (atTest(q, T)).map_comp]
                  _ = atTest(q, T).map (𝟙 _) := by
                        rw [Iso.inv_hom_id_app]
                  _ = 𝟙 _ := (atTest(q, T)).map_id _
              calc
                atTest(q, T).map ((A.unitIso T).hom.app w.fst) ≫
                    atTest(q, T).map ((mProj T 1).inv.app w) ≫
                    atTest(q, T).map ((mProj T 1).hom.app w) ≫
                    scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over
                      T 1 w.fst ≫ w.iso.hom
                  = (atTest(q, T).map ((A.unitIso T).hom.app w.fst) ≫
                    (atTest(q, T).map ((mProj T 1).inv.app w) ≫
                      atTest(q, T).map ((mProj T 1).hom.app w))) ≫
                      scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over
                        T 1 w.fst ≫ w.iso.hom := by
                          simp only [← Category.assoc]
                _ = (atTest(q, T).map ((A.unitIso T).hom.app w.fst) ≫
                      𝟙 ((atTest(q, T)).obj
                        ((atTest(first, T) ⋙ A.m T 1).obj w))) ≫
                      scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over
                        T 1 w.fst ≫ w.iso.hom := by rw [hcancel]
                _ = (atTest(q, T).map ((A.unitIso T).hom.app w.fst) ≫
                      scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over
                        T 1 w.fst) ≫ w.iso.hom := by
                  have hcomp :
                      atTest(q, T).map ((A.unitIso T).hom.app w.fst) ≫
                        𝟙 ((atTest(q, T)).obj
                          ((atTest(first, T) ⋙ A.m T 1).obj w)) =
                      atTest(q, T).map ((A.unitIso T).hom.app w.fst) := by
                    exact Category.comp_id _
                  rw [hcomp]
                  exact (Category.assoc _ _ _).symm
                _ = 𝟙 _ ≫ w.iso.hom := by
                  simpa using congrArg (fun f => f ≫ w.iso.hom) hUnit
                _ = w.iso.hom := by simp
                _ = (w.iso.hom ≫ atTest(g, T).map ((asIso (over(T, 1, w))).inv)) ≫
                      atTest(g, T).map (over(T, 1, w)) := by
                  have hOverInv :
                      atTest(g, T).map ((asIso (over(T, 1, w))).inv) ≫
                        atTest(g, T).map (over(T, 1, w)) =
                          𝟙 ((atTest(g, T)).obj w.snd) := by
                    calc
                      _ = atTest(g, T).map
                          ((asIso (over(T, 1, w))).inv ≫ over(T, 1, w)) := by
                            rw [← (atTest(g, T)).map_comp]
                      _ = atTest(g, T).map (𝟙 _) := by
                            simpa using congrArg (atTest(g, T)).map
                              (Iso.inv_hom_id ((asIso (over(T, 1, w))).hom))
                      _ = 𝟙 ((atTest(g, T)).obj w.snd) := by
                            rw [(atTest(g, T)).map_id]
                            rfl
                  simpa [hOverInv] using
                    (Category.assoc w.iso.hom
                      (atTest(g, T).map ((asIso (over(T, 1, w))).inv))
                      (atTest(g, T).map (over(T, 1, w)))).symm
    simpa using hGlue)



end HodgeAtoms.Cones
