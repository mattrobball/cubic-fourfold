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
/-- Objectwise zero comparison for the pulled-back action, before naturality is imposed. -/
@[blueprint "pointed_contracting_a1_action_pullback_pointwise_zero_components"]
theorem PointedContractingA1Action.pullbackPointwiseZeroComponents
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
    ∀ (eProj : maps.1.1 ≫ first ≅ g ≫ A.zeroSection)
      (mProj : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
        m T s ⋙ atTest(first, T) ≅ atTest(first, T) ⋙ A.m T s),
    (∀ (T : Scheme.{u}) (y : fibre(Y, T)),
      let e := atTest(maps.1.1, T).obj y
      let η := (eProj.hom.as.app ⟨op T⟩).toNatTrans.app y
      atTest(q, T).map η ≫
        (A.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app (atTest(g, T).obj y) =
      e.iso.hom ≫ atTest(g, T).map ((maps.1.2.hom.as.app ⟨op T⟩).toNatTrans.app y)) →
    (∀ (T : Scheme.{u}) (w : fibre(W, T)),
      atTest(q, T).map ((mProj T 0).hom.app w) ≫
        scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over T 0 w.fst ≫ w.iso.hom =
      ((m T 0).obj w).iso.hom ≫ atTest(g, T).map (over(T, 0, w))) →
    ∃ (component : ∀ (T : Scheme.{u}) (w : fibre(W, T)),
        (m T 0).obj w ≅ (atTest(qY, T) ⋙ atTest(maps.1.1, T)).obj w),
      (∀ (T : Scheme.{u}) (z : fibre(W, T)),
        atTest(qY, T).map ((component T z).hom) ≫
          (maps.1.2.hom.as.app ⟨op T⟩).toNatTrans.app (atTest(qY, T).obj z) =
            over(T, 0, z)) ∧
      (∀ (T : Scheme.{u}) (w : fibre(W, T)),
        atTest(first, T).map ((component T w).hom) ≫
          (eProj.hom.as.app ⟨op T⟩).toNatTrans.app w.snd =
        (mProj T 0).hom.app w ≫ (A.zeroIso T).hom.app w.fst ≫
          atTest(A.zeroSection, T).map w.iso.hom) := by
  intro W qY D line proj maps first m eProj mProj hZero hActionZero
  -- Cancellations for the modification components.
  have hEHom : ∀ (T : Scheme.{u}) (y : fibre(Y, T)),
      (eProj.inv.as.app ⟨op T⟩).toNatTrans.app y ≫
        (eProj.hom.as.app ⟨op T⟩).toNatTrans.app y = 𝟙 _ := by
    intro T y
    exact congrArg (fun μ => (μ.as.app ⟨op T⟩).toNatTrans.app y) eProj.inv_hom_id
  have hEInv : ∀ (T : Scheme.{u}) (y : fibre(Y, T)),
      (eProj.hom.as.app ⟨op T⟩).toNatTrans.app y ≫
        (eProj.inv.as.app ⟨op T⟩).toNatTrans.app y = 𝟙 _ := by
    intro T y
    exact congrArg (fun μ => (μ.as.app ⟨op T⟩).toNatTrans.app y) eProj.hom_inv_id
  have hMHom : ∀ (T : Scheme.{u}) (y : fibre(Y, T)),
      (maps.1.2.inv.as.app ⟨op T⟩).toNatTrans.app y ≫
        (maps.1.2.hom.as.app ⟨op T⟩).toNatTrans.app y = 𝟙 _ := by
    intro T y
    exact congrArg (fun μ => (μ.as.app ⟨op T⟩).toNatTrans.app y) maps.1.2.inv_hom_id
  have hMInv : ∀ (T : Scheme.{u}) (y : fibre(Y, T)),
      (maps.1.2.hom.as.app ⟨op T⟩).toNatTrans.app y ≫
        (maps.1.2.inv.as.app ⟨op T⟩).toNatTrans.app y = 𝟙 _ := by
    intro T y
    exact congrArg (fun μ => (μ.as.app ⟨op T⟩).toNatTrans.app y) maps.1.2.hom_inv_id
  -- The component isomorphism, glued from its two projections.
  refine ⟨fun T w => CategoricalPullback.mkIso
    (((mProj T 0).app w) ≪≫ ((A.zeroIso T).app w.fst) ≪≫
      ((atTest(A.zeroSection, T)).mapIso w.iso) ≪≫
        ({ hom := (eProj.hom.as.app ⟨op T⟩).toNatTrans.app w.snd
           inv := (eProj.inv.as.app ⟨op T⟩).toNatTrans.app w.snd
           hom_inv_id := hEInv T w.snd
           inv_hom_id := hEHom T w.snd } :
          (((atTest(qY, T) ⋙ atTest(maps.1.1, T)).obj w).fst ≅
            (atTest(A.zeroSection, T)).obj ((atTest(g, T)).obj w.snd))).symm)
    ((asIso (over(T, 0, w))) ≪≫
      ({ hom := (maps.1.2.hom.as.app ⟨op T⟩).toNatTrans.app (atTest(qY, T).obj w)
         inv := (maps.1.2.inv.as.app ⟨op T⟩).toNatTrans.app (atTest(qY, T).obj w)
         hom_inv_id := hMInv T (atTest(qY, T).obj w)
         inv_hom_id := hMHom T (atTest(qY, T).obj w) } :
        (((atTest(qY, T) ⋙ atTest(maps.1.1, T)).obj w).snd ≅
          (atTest(qY, T)).obj w)).symm)
    ?_, ?_, ?_⟩
  · -- glue compatibility
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
      Functor.mapIso_hom, Functor.mapIso_inv, Iso.trans_inv, Iso.symm_inv]
    have hZeroQ : (atTest(q, T)).map
          ((eProj.hom.as.app ⟨op T⟩).toNatTrans.app ((atTest(qY, T)).obj w)) ≫
        (A.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app
          ((atTest(g, T)).obj ((atTest(qY, T)).obj w)) =
        (((atTest(qY, T) ⋙ atTest(maps.1.1, T))).obj w).iso.hom ≫
          (atTest(g, T)).map
            ((maps.1.2.hom.as.app ⟨op T⟩).toNatTrans.app ((atTest(qY, T)).obj w)) :=
      hZero T ((atTest(qY, T)).obj w)
    have hNatS : (atTest(q, T)).map ((atTest(A.zeroSection, T)).map w.iso.hom) ≫
        (A.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app ((atTest(g, T)).obj ((atTest(qY, T)).obj w)) =
        (A.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app ((atTest(q, T)).obj w.fst) ≫
          w.iso.hom :=
      (A.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.naturality w.iso.hom
    have hCoh : (atTest(q, T)).map ((A.zeroIso T).hom.app w.fst) ≫
        (A.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app ((atTest(q, T)).obj w.fst) =
        scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over T 0 w.fst :=
      A.coherence.2.1 T w.fst
    have hEi : (eProj.inv.as.app ⟨op T⟩).toNatTrans.app w.snd =
        (eProj.inv.as.app ⟨op T⟩).toNatTrans.app ((atTest(qY, T)).obj w) := rfl
    have hMid : (atTest(q, T)).map ((eProj.inv.as.app ⟨op T⟩).toNatTrans.app w.snd) ≫
        (atTest(q, T)).map ((eProj.hom.as.app ⟨op T⟩).toNatTrans.app ((atTest(qY, T)).obj w)) = 𝟙 _ := by
      rw [← Functor.map_comp, hEi, hEHom T ((atTest(qY, T)).obj w)]
      exact (atTest(q, T)).map_id _
    apply (cancel_mono ((atTest(g, T)).map ((maps.1.2.hom.as.app ⟨op T⟩).toNatTrans.app ((atTest(qY, T)).obj w)))).1
    calc (((atTest(q, T)).map
            ((mProj T 0).hom.app w ≫ (A.zeroIso T).hom.app w.fst ≫
              (atTest(A.zeroSection, T)).map w.iso.hom ≫
                (eProj.inv.as.app ⟨op T⟩).toNatTrans.app w.snd) ≫
              (((atTest(qY, T) ⋙ atTest(maps.1.1, T))).obj w).iso.hom) ≫
            (atTest(g, T)).map ((maps.1.2.hom.as.app ⟨op T⟩).toNatTrans.app ((atTest(qY, T)).obj w)))
        = (atTest(q, T)).map
            ((mProj T 0).hom.app w ≫ (A.zeroIso T).hom.app w.fst ≫
              (atTest(A.zeroSection, T)).map w.iso.hom ≫
                (eProj.inv.as.app ⟨op T⟩).toNatTrans.app w.snd) ≫
              ((((atTest(qY, T) ⋙ atTest(maps.1.1, T))).obj w).iso.hom ≫
                (atTest(g, T)).map ((maps.1.2.hom.as.app ⟨op T⟩).toNatTrans.app ((atTest(qY, T)).obj w))) := by
          rw [Category.assoc]
      _ = (atTest(q, T)).map
            ((mProj T 0).hom.app w ≫ (A.zeroIso T).hom.app w.fst ≫
              (atTest(A.zeroSection, T)).map w.iso.hom ≫
                (eProj.inv.as.app ⟨op T⟩).toNatTrans.app w.snd) ≫
              ((atTest(q, T)).map ((eProj.hom.as.app ⟨op T⟩).toNatTrans.app ((atTest(qY, T)).obj w)) ≫
                (A.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app ((atTest(g, T)).obj ((atTest(qY, T)).obj w))) := by
          rw [← hZeroQ]
      _ = (atTest(q, T)).map ((mProj T 0).hom.app w) ≫
            ((atTest(q, T)).map ((A.zeroIso T).hom.app w.fst) ≫
              ((atTest(q, T)).map ((atTest(A.zeroSection, T)).map w.iso.hom) ≫
                ((atTest(q, T)).map ((eProj.inv.as.app ⟨op T⟩).toNatTrans.app w.snd) ≫
                  ((atTest(q, T)).map ((eProj.hom.as.app ⟨op T⟩).toNatTrans.app ((atTest(qY, T)).obj w)) ≫
                    (A.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app ((atTest(g, T)).obj ((atTest(qY, T)).obj w)))))) := by
          simp [Functor.map_comp, Category.assoc]
      _ = (atTest(q, T)).map ((mProj T 0).hom.app w) ≫
            ((atTest(q, T)).map ((A.zeroIso T).hom.app w.fst) ≫
              ((atTest(q, T)).map ((atTest(A.zeroSection, T)).map w.iso.hom) ≫
                (A.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app ((atTest(g, T)).obj ((atTest(qY, T)).obj w)))) := by
          rw [← Category.assoc ((atTest(q, T)).map ((eProj.inv.as.app ⟨op T⟩).toNatTrans.app w.snd))
            ((atTest(q, T)).map ((eProj.hom.as.app ⟨op T⟩).toNatTrans.app ((atTest(qY, T)).obj w)))
            ((A.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app ((atTest(g, T)).obj ((atTest(qY, T)).obj w))),
            hMid, Category.id_comp]
      _ = (atTest(q, T)).map ((mProj T 0).hom.app w) ≫
            ((atTest(q, T)).map ((A.zeroIso T).hom.app w.fst) ≫
              ((A.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app ((atTest(q, T)).obj w.fst) ≫
                w.iso.hom)) := by
          rw [hNatS]
      _ = (atTest(q, T)).map ((mProj T 0).hom.app w) ≫
            (((atTest(q, T)).map ((A.zeroIso T).hom.app w.fst) ≫
              (A.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app ((atTest(q, T)).obj w.fst)) ≫
                w.iso.hom) := by
          rw [← Category.assoc ((atTest(q, T)).map ((A.zeroIso T).hom.app w.fst))
            ((A.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app ((atTest(q, T)).obj w.fst)) w.iso.hom]
      _ = (atTest(q, T)).map ((mProj T 0).hom.app w) ≫
            (scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over T 0 w.fst ≫ w.iso.hom) := by
          rw [hCoh]
      _ = ((m T 0).obj w).iso.hom ≫
            (atTest(g, T)).map (scalarOverAt (S := S) (X := Y) (Z := W) qY pY maps.2.1 maps.2.2 T 0 w) := by
          rw [hActionZero T w]
      _ = (((m T 0).obj w).iso.hom ≫
            (atTest(g, T)).map
              (scalarOverAt (S := S) (X := Y) (Z := W) qY pY maps.2.1 maps.2.2 T 0 w ≫
                (maps.1.2.inv.as.app ⟨op T⟩).toNatTrans.app ((atTest(qY, T)).obj w))) ≫
              (atTest(g, T)).map ((maps.1.2.hom.as.app ⟨op T⟩).toNatTrans.app ((atTest(qY, T)).obj w)) := by
          have hcancel : (atTest(g, T)).map ((maps.1.2.inv.as.app ⟨op T⟩).toNatTrans.app ((atTest(qY, T)).obj w)) ≫
              (atTest(g, T)).map ((maps.1.2.hom.as.app ⟨op T⟩).toNatTrans.app ((atTest(qY, T)).obj w)) =
            𝟙 _ := by
            rw [← (atTest(g, T)).map_comp _ _, hMHom T ((atTest(qY, T)).obj w)]
            exact (atTest(g, T)).map_id _
          rw [Functor.map_comp, Category.assoc, Category.assoc, hcancel]
          exact (Category.comp_id (((m T 0).obj w).iso.hom ≫ (atTest(g, T)).map (over(T, 0, w)))).symm.trans
            (Category.assoc ((m T 0).obj w).iso.hom ((atTest(g, T)).map (over(T, 0, w))) (𝟙 _))
  · -- first law (over Y)
    intro T z
    simp [Category.assoc, qY, TauCeti.Stack.twoFiberProduct.snd,
      TauCeti.Stack.twoFiberProduct.map_map_snd',
      CategoricalPullback.mkIso_hom_snd, Iso.trans_hom, Iso.symm_hom, hMHom,
      Category.comp_id, Category.id_comp]
    exact Category.comp_id _
  · -- second law (over Z)
    intro T w
    simp [Category.assoc, first, TauCeti.Stack.twoFiberProduct.fst,
      TauCeti.Stack.twoFiberProduct.map_map_fst',
      CategoricalPullback.mkIso_hom_fst, Iso.trans_hom, Iso.symm_hom, hEHom]

end HodgeAtoms.Cones

