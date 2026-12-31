module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_m

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.Cones
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.IntrinsicConeDescent

universe u

set_option quotPrecheck false

local notation "fibre(" W ", " T ")" => (W).toSchPseudofunctor.obj ⟨op T⟩

set_option backward.isDefEq.respectTransparency false in
/-- The three over-`X` laws for a restricted action on one test fibre: given
an abstract restricted action `a` on `Y` with over comparison `o` satisfying
the base formula `hbase`, an abstract restricted zero section `zG` with
comparison `cz` and over comparison `oz` satisfying `hzero`, the inclusion
comparison `c`, and unit, zero and multiplication comparisons for `a` whose
images under the inclusion are exactly the unit, zero and product image
equations of `restrictedFibreActionIsos`, the unit, zero and multiplication
comparisons for `a` are over `X` at `T`. Here `πG` is abstract with
`πG = inc.vcomp π`. No coherence for `a` is assumed. -/
theorem restrictedFibreAction_over {S : Scheme.{u}} {X Z : StackInGroupoids.{u}}
    (p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    {Y : StackInGroupoids.{u}} (inc : Y.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (A : PointedContractingA1Action X Z π p)
    (πG : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (hπG : πG = inc.vcomp π)
    (T : Scheme.{u})
    (a : actionDomain X Y πG p ⟶ Y.toSchPseudofunctor)
    (o : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := actionDomain X Y πG p) (G := X.toSchPseudofunctor))
        (a.vcomp πG)
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) p) πG).vcomp πG))
    (zG : X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (cz : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := X.toSchPseudofunctor) (G := Z.toSchPseudofunctor))
        (zG.vcomp inc) A.zeroSection)
    (oz : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := X.toSchPseudofunctor) (G := X.toSchPseudofunctor))
        (zG.vcomp πG) (𝟙 X.toSchPseudofunctor))
    (c : ∀ s : Γ(T, ⊤),
        ((scalarSectionOnTest πG p T s ⋙ (a.app ⟨op T⟩).toFunctor) ⋙
            (inc.app ⟨op T⟩).toFunctor ≅
          (inc.app ⟨op T⟩).toFunctor ⋙ A.m T s))
    (unitIsoG : 𝟭 (fibre(Y, T)) ≅
        scalarSectionOnTest πG p T 1 ⋙ (a.app ⟨op T⟩).toFunctor)
    (zeroIsoG : scalarSectionOnTest πG p T 0 ⋙ (a.app ⟨op T⟩).toFunctor ≅
        (πG.app ⟨op T⟩).toFunctor ⋙ (zG.app ⟨op T⟩).toFunctor)
    (assocIsoG : ∀ s t : Γ(T, ⊤),
        scalarSectionOnTest πG p T (s * t) ⋙ (a.app ⟨op T⟩).toFunctor ≅
          (scalarSectionOnTest πG p T t ⋙ (a.app ⟨op T⟩).toFunctor) ⋙
            (scalarSectionOnTest πG p T s ⋙ (a.app ⟨op T⟩).toFunctor))
    (hbase : ∀ (s : Γ(T, ⊤)) (z : fibre(Y, T)),
      scalarOverAt πG p a o T s z =
        eqToHom (congrArg
            (fun φ => (φ.app ⟨op T⟩).toFunctor.obj
              ((scalarSectionOnTest πG p T s ⋙ (a.app ⟨op T⟩).toFunctor).obj z)) hπG) ≫
          (π.app ⟨op T⟩).toFunctor.map ((c s).hom.app z) ≫
          scalarOverAt π p A.action A.action_over T s
            ((inc.app ⟨op T⟩).toFunctor.obj z) ≫
          eqToHom (congrArg
            (fun φ => (φ.app ⟨op T⟩).toFunctor.obj z) hπG.symm))
    (hzero : ∀ x : fibre(X, T),
      (oz.hom.as.app ⟨op T⟩).toNatTrans.app x =
        eqToHom (congrArg
            (fun φ => (φ.app ⟨op T⟩).toFunctor.obj
              ((zG.app ⟨op T⟩).toFunctor.obj x)) hπG) ≫
          (π.app ⟨op T⟩).toFunctor.map ((cz.hom.as.app ⟨op T⟩).toNatTrans.app x) ≫
          (A.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app x)
    (hunitEq : ∀ z : fibre(Y, T),
      (inc.app ⟨op T⟩).toFunctor.map ((unitIsoG).hom.app z) ≫
          (c 1).hom.app z =
        (A.unitIso T).hom.app ((inc.app ⟨op T⟩).toFunctor.obj z))
    (hzeroEq : ∀ z : fibre(Y, T),
      (inc.app ⟨op T⟩).toFunctor.map ((zeroIsoG).hom.app z) ≫
          (cz.hom.as.app ⟨op T⟩).toNatTrans.app
            ((πG.app ⟨op T⟩).toFunctor.obj z) =
        (c 0).hom.app z ≫
          (A.zeroIso T).hom.app ((inc.app ⟨op T⟩).toFunctor.obj z) ≫
          (A.zeroSection.app ⟨op T⟩).toFunctor.map
            (((eqToIso hπG.symm).hom.as.app ⟨op T⟩).toNatTrans.app z))
    (hmulEq : ∀ (s t : Γ(T, ⊤)) (z : fibre(Y, T)),
      (c (s * t)).hom.app z ≫
          (A.assocIso T s t).hom.app ((inc.app ⟨op T⟩).toFunctor.obj z) =
        (inc.app ⟨op T⟩).toFunctor.map ((assocIsoG s t).hom.app z) ≫
          (c s).hom.app
            ((scalarSectionOnTest πG p T t ⋙ (a.app ⟨op T⟩).toFunctor).obj z) ≫
          (A.m T s).map ((c t).hom.app z)) :
    (∀ z : fibre(Y, T),
      (πG.app ⟨op T⟩).toFunctor.map ((unitIsoG).hom.app z) ≫
        scalarOverAt πG p a o T 1 z = 𝟙 _) ∧
    (∀ z : fibre(Y, T),
      (πG.app ⟨op T⟩).toFunctor.map ((zeroIsoG).hom.app z) ≫
        (oz.hom.as.app ⟨op T⟩).toNatTrans.app
          ((πG.app ⟨op T⟩).toFunctor.obj z) =
        scalarOverAt πG p a o T 0 z) ∧
    (∀ (s t : Γ(T, ⊤)) (z : fibre(Y, T)),
      (πG.app ⟨op T⟩).toFunctor.map ((assocIsoG s t).hom.app z) ≫
        scalarOverAt πG p a o T s
          ((scalarSectionOnTest πG p T t ⋙ (a.app ⟨op T⟩).toFunctor).obj z) ≫
        scalarOverAt πG p a o T t z =
        scalarOverAt πG p a o T (s * t) z) := by
  have hgen :∀ {φ ψ : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor} (h : φ = ψ)
      {x y : fibre(Y, T)} (f : x ⟶ y),
      (φ.app ⟨op T⟩).toFunctor.map f ≫
          eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj y) h) =
        eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj x) h) ≫
          (ψ.app ⟨op T⟩).toFunctor.map f := by
    intro φ ψ h x y f
    cases h
    simp
  have hπGmap : ∀ {x y : fibre(Y, T)} (f : x ⟶ y),
      (πG.app ⟨op T⟩).toFunctor.map f ≫
          eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj y) hπG) =
        eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj x) hπG) ≫
          (π.app ⟨op T⟩).toFunctor.map ((inc.app ⟨op T⟩).toFunctor.map f) := by
    intro x y f
    exact hgen hπG f
  have hgenInv : ∀ {φ ψ : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
      (h : φ = ψ) (x : fibre(Y, T)),
      eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj x) h) ≫
          eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj x) h.symm) =
        𝟙 ((φ.app ⟨op T⟩).toFunctor.obj x) := by
    intro φ ψ h x
    cases h
    simp
  have hcancelInv : ∀ x : fibre(Y, T),
      eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj x) hπG) ≫
          eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj x) hπG.symm) =
        𝟙 ((πG.app ⟨op T⟩).toFunctor.obj x) :=
    fun x => hgenInv hπG x
  have hcancelMid : ∀ x : fibre(Y, T),
      eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj x) hπG.symm) ≫
          eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj x) hπG) =
        𝟙 (((inc.vcomp π).app ⟨op T⟩).toFunctor.obj x) :=
    fun x => hgenInv hπG.symm x
  have hretr : ∀ z : fibre(Y, T),
      (((eqToIso hπG.symm).hom.as.app ⟨op T⟩).toNatTrans.app z) =
        eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj z) hπG.symm) := by
    intro z
    simp
  have hnatZero : ∀ {x y : fibre(X, T)} (f : x ⟶ y),
      (π.app ⟨op T⟩).toFunctor.map ((A.zeroSection.app ⟨op T⟩).toFunctor.map f) ≫
          (A.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app y =
        (A.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app x ≫ f := by
    intro x y f
    exact (A.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.naturality f
  have hnatAct : ∀ (s : Γ(T, ⊤)) {w₁ w₂ : fibre(Z, T)} (ψ : w₁ ⟶ w₂),
      (π.app ⟨op T⟩).toFunctor.map ((A.m T s).map ψ) ≫
          scalarOverAt π p A.action A.action_over T s w₂ =
        scalarOverAt π p A.action A.action_over T s w₁ ≫
          (π.app ⟨op T⟩).toFunctor.map ψ := by
    intro s w₁ w₂ ψ
    simpa [scalarOverAt, PointedContractingA1Action.m,
      TauCeti.Stack.twoFiberProduct.snd, scalarSectionOnTest,
      CategoryTheory.Limits.CategoricalPullback.π₂_map] using
      (A.action_over.hom.as.app ⟨op T⟩).toNatTrans.naturality
        ((scalarSectionOnTest π p T s).map ψ)
  have hAmbUnit : ∀ zZ : fibre(Z, T),
      (π.app ⟨op T⟩).toFunctor.map ((A.unitIso T).hom.app zZ) ≫
          scalarOverAt π p A.action A.action_over T 1 zZ = 𝟙 _ :=
    A.coherence.1 T
  have hAmbZero : ∀ zZ : fibre(Z, T),
      (π.app ⟨op T⟩).toFunctor.map ((A.zeroIso T).hom.app zZ) ≫
          (A.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app
            ((π.app ⟨op T⟩).toFunctor.obj zZ) =
        scalarOverAt π p A.action A.action_over T 0 zZ :=
    A.coherence.2.1 T
  have hAmbZero' : ∀ z : fibre(Y, T),
      (π.app ⟨op T⟩).toFunctor.map
          ((A.zeroIso T).hom.app ((inc.app ⟨op T⟩).toFunctor.obj z)) ≫
          (A.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app
            (((inc.vcomp π).app ⟨op T⟩).toFunctor.obj z) =
        scalarOverAt π p A.action A.action_over T 0
          ((inc.app ⟨op T⟩).toFunctor.obj z) :=
    fun z => hAmbZero ((inc.app ⟨op T⟩).toFunctor.obj z)
  have hAmbMul : ∀ (s t : Γ(T, ⊤)) (zZ : fibre(Z, T)),
      (π.app ⟨op T⟩).toFunctor.map ((A.assocIso T s t).hom.app zZ) ≫
          scalarOverAt π p A.action A.action_over T s ((A.m T t).obj zZ) ≫
          scalarOverAt π p A.action A.action_over T t zZ =
        scalarOverAt π p A.action A.action_over T (s * t) zZ :=
    A.coherence.2.2.1 T
  refine ⟨fun z => ?_, fun z => ?_, fun s t z => ?_⟩
  · have keyUnit : ∀ z : fibre(Y, T),
        (πG.app ⟨op T⟩).toFunctor.map ((unitIsoG).hom.app z) ≫
          scalarOverAt πG p a o T 1 z = 𝟙 _ := by
      intro z
      calc (πG.app ⟨op T⟩).toFunctor.map ((unitIsoG).hom.app z) ≫
              scalarOverAt πG p a o T 1 z
          = ((πG.app ⟨op T⟩).toFunctor.map ((unitIsoG).hom.app z) ≫
              eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj
                ((scalarSectionOnTest πG p T 1 ⋙ (a.app ⟨op T⟩).toFunctor).obj z)) hπG)) ≫
            ((π.app ⟨op T⟩).toFunctor.map ((c 1).hom.app z) ≫
              scalarOverAt π p A.action A.action_over T 1
                ((inc.app ⟨op T⟩).toFunctor.obj z) ≫
              eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj z) hπG.symm)) := by
            rw [hbase 1 z]
            exact (CategoryTheory.Category.assoc _ _ _).symm
        _ = ((eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj z) hπG) ≫
              (π.app ⟨op T⟩).toFunctor.map
                ((inc.app ⟨op T⟩).toFunctor.map ((unitIsoG).hom.app z))) ≫
            ((π.app ⟨op T⟩).toFunctor.map ((c 1).hom.app z) ≫
              scalarOverAt π p A.action A.action_over T 1
                ((inc.app ⟨op T⟩).toFunctor.obj z) ≫
              eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj z) hπG.symm))) := by
            rw [hπGmap]
        _ = ((eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj z) hπG) ≫
              ((π.app ⟨op T⟩).toFunctor.map
                  ((inc.app ⟨op T⟩).toFunctor.map ((unitIsoG).hom.app z)) ≫
                (π.app ⟨op T⟩).toFunctor.map ((c 1).hom.app z))) ≫
            (scalarOverAt π p A.action A.action_over T 1
                ((inc.app ⟨op T⟩).toFunctor.obj z) ≫
              eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj z) hπG.symm))) := by
            simp only [CategoryTheory.Category.assoc]
        _ = ((eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj z) hπG) ≫
              (π.app ⟨op T⟩).toFunctor.map
                ((A.unitIso T).hom.app ((inc.app ⟨op T⟩).toFunctor.obj z))) ≫
            (scalarOverAt π p A.action A.action_over T 1
                ((inc.app ⟨op T⟩).toFunctor.obj z) ≫
              eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj z) hπG.symm))) := by
            rw [← CategoryTheory.Functor.map_comp, hunitEq z]
        _ = eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj z) hπG) ≫
            (((π.app ⟨op T⟩).toFunctor.map
                ((A.unitIso T).hom.app ((inc.app ⟨op T⟩).toFunctor.obj z)) ≫
              scalarOverAt π p A.action A.action_over T 1
                ((inc.app ⟨op T⟩).toFunctor.obj z)) ≫
              eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj z) hπG.symm)) := by
            simp only [CategoryTheory.Category.assoc]
        _ = eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj z) hπG) ≫
            ((𝟙 ((π.app ⟨op T⟩).toFunctor.obj ((𝟭 (fibre(Z, T))).obj
                ((inc.app ⟨op T⟩).toFunctor.obj z)))) ≫
              eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj z) hπG.symm)) := by
            rw [hAmbUnit ((inc.app ⟨op T⟩).toFunctor.obj z)]
        _ = eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj z) hπG) ≫
            eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj z) hπG.symm) := by
            erw [CategoryTheory.Category.id_comp]
        _ = 𝟙 _ := by rw [hcancelInv z]
    exact keyUnit z
  · have keyZero : ∀ z : fibre(Y, T),
        (πG.app ⟨op T⟩).toFunctor.map ((zeroIsoG).hom.app z) ≫
          (oz.hom.as.app ⟨op T⟩).toNatTrans.app ((πG.app ⟨op T⟩).toFunctor.obj z) =
          scalarOverAt πG p a o T 0 z := by
      intro z
      calc (πG.app ⟨op T⟩).toFunctor.map ((zeroIsoG).hom.app z) ≫
              (oz.hom.as.app ⟨op T⟩).toNatTrans.app ((πG.app ⟨op T⟩).toFunctor.obj z)
          = ((πG.app ⟨op T⟩).toFunctor.map ((zeroIsoG).hom.app z) ≫
              eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj
                ((zG.app ⟨op T⟩).toFunctor.obj ((πG.app ⟨op T⟩).toFunctor.obj z))) hπG)) ≫
            ((π.app ⟨op T⟩).toFunctor.map
                ((cz.hom.as.app ⟨op T⟩).toNatTrans.app ((πG.app ⟨op T⟩).toFunctor.obj z)) ≫
              (A.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app
                ((πG.app ⟨op T⟩).toFunctor.obj z)) := by
            rw [hzero ((πG.app ⟨op T⟩).toFunctor.obj z)]
            exact (CategoryTheory.Category.assoc _ _ _).symm
        _ = ((eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj
                  ((scalarSectionOnTest πG p T 0 ⋙ (a.app ⟨op T⟩).toFunctor).obj z)) hπG) ≫
              (π.app ⟨op T⟩).toFunctor.map
                ((inc.app ⟨op T⟩).toFunctor.map ((zeroIsoG).hom.app z))) ≫
            ((π.app ⟨op T⟩).toFunctor.map
                ((cz.hom.as.app ⟨op T⟩).toNatTrans.app ((πG.app ⟨op T⟩).toFunctor.obj z)) ≫
              (A.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app
                ((πG.app ⟨op T⟩).toFunctor.obj z))) := by
            rw [hπGmap]
        _ = ((eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj
                  ((scalarSectionOnTest πG p T 0 ⋙ (a.app ⟨op T⟩).toFunctor).obj z)) hπG) ≫
              ((π.app ⟨op T⟩).toFunctor.map
                  ((inc.app ⟨op T⟩).toFunctor.map ((zeroIsoG).hom.app z)) ≫
                (π.app ⟨op T⟩).toFunctor.map
                  ((cz.hom.as.app ⟨op T⟩).toNatTrans.app ((πG.app ⟨op T⟩).toFunctor.obj z)))) ≫
            (A.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app
              ((πG.app ⟨op T⟩).toFunctor.obj z)) := by
            simp only [CategoryTheory.Category.assoc]
        _ = ((eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj
                  ((scalarSectionOnTest πG p T 0 ⋙ (a.app ⟨op T⟩).toFunctor).obj z)) hπG) ≫
              (π.app ⟨op T⟩).toFunctor.map
                ((c 0).hom.app z ≫
                  (A.zeroIso T).hom.app ((inc.app ⟨op T⟩).toFunctor.obj z) ≫
                  (A.zeroSection.app ⟨op T⟩).toFunctor.map
                    (((eqToIso hπG.symm).hom.as.app ⟨op T⟩).toNatTrans.app z))) ≫
            (A.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app
              ((πG.app ⟨op T⟩).toFunctor.obj z)) := by
            rw [← CategoryTheory.Functor.map_comp, hzeroEq z]
        _ = ((eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj
                  ((scalarSectionOnTest πG p T 0 ⋙ (a.app ⟨op T⟩).toFunctor).obj z)) hπG) ≫
              (π.app ⟨op T⟩).toFunctor.map ((c 0).hom.app z) ≫
              (π.app ⟨op T⟩).toFunctor.map
                ((A.zeroIso T).hom.app ((inc.app ⟨op T⟩).toFunctor.obj z))) ≫
            ((π.app ⟨op T⟩).toFunctor.map
                ((A.zeroSection.app ⟨op T⟩).toFunctor.map
                  (((eqToIso hπG.symm).hom.as.app ⟨op T⟩).toNatTrans.app z)) ≫
              (A.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app
                ((πG.app ⟨op T⟩).toFunctor.obj z))) := by
            rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
            simp only [CategoryTheory.Category.assoc]
        _ = ((eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj
                  ((scalarSectionOnTest πG p T 0 ⋙ (a.app ⟨op T⟩).toFunctor).obj z)) hπG) ≫
              (π.app ⟨op T⟩).toFunctor.map ((c 0).hom.app z) ≫
              (π.app ⟨op T⟩).toFunctor.map
                ((A.zeroIso T).hom.app ((inc.app ⟨op T⟩).toFunctor.obj z))) ≫
            (((A.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app
                (((inc.vcomp π).app ⟨op T⟩).toFunctor.obj z)) ≫
              (((eqToIso hπG.symm).hom.as.app ⟨op T⟩).toNatTrans.app z))) := by
            erw [hnatZero (((eqToIso hπG.symm).hom.as.app ⟨op T⟩).toNatTrans.app z)]
        _ = eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj
                  ((scalarSectionOnTest πG p T 0 ⋙ (a.app ⟨op T⟩).toFunctor).obj z)) hπG) ≫
              (π.app ⟨op T⟩).toFunctor.map ((c 0).hom.app z) ≫
              (((π.app ⟨op T⟩).toFunctor.map
                  ((A.zeroIso T).hom.app ((inc.app ⟨op T⟩).toFunctor.obj z)) ≫
                (A.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app
                  (((inc.vcomp π).app ⟨op T⟩).toFunctor.obj z)) ≫
                (((eqToIso hπG.symm).hom.as.app ⟨op T⟩).toNatTrans.app z)) := by
            simp only [CategoryTheory.Category.assoc]
        _ = eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj
                  ((scalarSectionOnTest πG p T 0 ⋙ (a.app ⟨op T⟩).toFunctor).obj z)) hπG) ≫
              (π.app ⟨op T⟩).toFunctor.map ((c 0).hom.app z) ≫
              ((scalarOverAt π p A.action A.action_over T 0
                  ((inc.app ⟨op T⟩).toFunctor.obj z)) ≫
                (((eqToIso hπG.symm).hom.as.app ⟨op T⟩).toNatTrans.app z)) := by
            rw [hAmbZero' z]
        _ = eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj
                  ((scalarSectionOnTest πG p T 0 ⋙ (a.app ⟨op T⟩).toFunctor).obj z)) hπG) ≫
              (π.app ⟨op T⟩).toFunctor.map ((c 0).hom.app z) ≫
              scalarOverAt π p A.action A.action_over T 0
                ((inc.app ⟨op T⟩).toFunctor.obj z) ≫
              eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj z) hπG.symm) := by
            rw [hretr z]
        _ = scalarOverAt πG p a o T 0 z := by rw [hbase 0 z]
    exact keyZero z
  · have keyMul : ∀ (s t : Γ(T, ⊤)) (z : fibre(Y, T)),
        (πG.app ⟨op T⟩).toFunctor.map ((assocIsoG s t).hom.app z) ≫
          scalarOverAt πG p a o T s
            ((scalarSectionOnTest πG p T t ⋙ (a.app ⟨op T⟩).toFunctor).obj z) ≫
          scalarOverAt πG p a o T t z =
          scalarOverAt πG p a o T (s * t) z := by
      intro s t z
      calc (πG.app ⟨op T⟩).toFunctor.map ((assocIsoG s t).hom.app z) ≫
              scalarOverAt πG p a o T s
                ((scalarSectionOnTest πG p T t ⋙ (a.app ⟨op T⟩).toFunctor).obj z) ≫
              scalarOverAt πG p a o T t z
          = (πG.app ⟨op T⟩).toFunctor.map ((assocIsoG s t).hom.app z) ≫
            ((eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj
                  ((scalarSectionOnTest πG p T s ⋙ (a.app ⟨op T⟩).toFunctor).obj
                    ((scalarSectionOnTest πG p T t ⋙ (a.app ⟨op T⟩).toFunctor).obj z))) hπG) ≫
                (π.app ⟨op T⟩).toFunctor.map
                  ((c s).hom.app ((scalarSectionOnTest πG p T t ⋙ (a.app ⟨op T⟩).toFunctor).obj z)) ≫
                scalarOverAt π p A.action A.action_over T s
                  ((inc.app ⟨op T⟩).toFunctor.obj
                    ((scalarSectionOnTest πG p T t ⋙ (a.app ⟨op T⟩).toFunctor).obj z)) ≫
                eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj
                    ((scalarSectionOnTest πG p T t ⋙ (a.app ⟨op T⟩).toFunctor).obj z)) hπG.symm)) ≫
              (eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj
                    ((scalarSectionOnTest πG p T t ⋙ (a.app ⟨op T⟩).toFunctor).obj z)) hπG) ≫
                (π.app ⟨op T⟩).toFunctor.map ((c t).hom.app z) ≫
                scalarOverAt π p A.action A.action_over T t
                  ((inc.app ⟨op T⟩).toFunctor.obj z) ≫
                eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj z) hπG.symm))) := by
            rw [hbase s ((scalarSectionOnTest πG p T t ⋙ (a.app ⟨op T⟩).toFunctor).obj z),
              hbase t z]
        _ = (πG.app ⟨op T⟩).toFunctor.map ((assocIsoG s t).hom.app z) ≫
            (eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj
                  ((scalarSectionOnTest πG p T s ⋙ (a.app ⟨op T⟩).toFunctor).obj
                    ((scalarSectionOnTest πG p T t ⋙ (a.app ⟨op T⟩).toFunctor).obj z))) hπG) ≫
              (π.app ⟨op T⟩).toFunctor.map
                ((c s).hom.app ((scalarSectionOnTest πG p T t ⋙ (a.app ⟨op T⟩).toFunctor).obj z)) ≫
              scalarOverAt π p A.action A.action_over T s
                ((inc.app ⟨op T⟩).toFunctor.obj
                  ((scalarSectionOnTest πG p T t ⋙ (a.app ⟨op T⟩).toFunctor).obj z)) ≫
              ((eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj
                    ((scalarSectionOnTest πG p T t ⋙ (a.app ⟨op T⟩).toFunctor).obj z)) hπG.symm) ≫
                eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj
                    ((scalarSectionOnTest πG p T t ⋙ (a.app ⟨op T⟩).toFunctor).obj z)) hπG)) ≫
                ((π.app ⟨op T⟩).toFunctor.map ((c t).hom.app z) ≫
                  scalarOverAt π p A.action A.action_over T t
                    ((inc.app ⟨op T⟩).toFunctor.obj z) ≫
                  eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj z) hπG.symm)))) := by
            simp only [CategoryTheory.Category.assoc]
        _ = (πG.app ⟨op T⟩).toFunctor.map ((assocIsoG s t).hom.app z) ≫
            (eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj
                  ((scalarSectionOnTest πG p T s ⋙ (a.app ⟨op T⟩).toFunctor).obj
                    ((scalarSectionOnTest πG p T t ⋙ (a.app ⟨op T⟩).toFunctor).obj z))) hπG) ≫
              (π.app ⟨op T⟩).toFunctor.map
                ((c s).hom.app ((scalarSectionOnTest πG p T t ⋙ (a.app ⟨op T⟩).toFunctor).obj z)) ≫
              scalarOverAt π p A.action A.action_over T s
                ((inc.app ⟨op T⟩).toFunctor.obj
                  ((scalarSectionOnTest πG p T t ⋙ (a.app ⟨op T⟩).toFunctor).obj z)) ≫
              ((𝟙 (((inc.vcomp π).app ⟨op T⟩).toFunctor.obj
                  ((scalarSectionOnTest πG p T t ⋙ (a.app ⟨op T⟩).toFunctor).obj z))) ≫
                ((π.app ⟨op T⟩).toFunctor.map ((c t).hom.app z) ≫
                  scalarOverAt π p A.action A.action_over T t
                    ((inc.app ⟨op T⟩).toFunctor.obj z) ≫
                  eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj z) hπG.symm)))) := by
            rw [hcancelMid ((scalarSectionOnTest πG p T t ⋙ (a.app ⟨op T⟩).toFunctor).obj z)]
        _ = ((πG.app ⟨op T⟩).toFunctor.map ((assocIsoG s t).hom.app z) ≫
              eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj
                ((scalarSectionOnTest πG p T s ⋙ (a.app ⟨op T⟩).toFunctor).obj
                  ((scalarSectionOnTest πG p T t ⋙ (a.app ⟨op T⟩).toFunctor).obj z))) hπG)) ≫
              ((π.app ⟨op T⟩).toFunctor.map
                  ((c s).hom.app ((scalarSectionOnTest πG p T t ⋙ (a.app ⟨op T⟩).toFunctor).obj z)) ≫
                scalarOverAt π p A.action A.action_over T s
                  ((inc.app ⟨op T⟩).toFunctor.obj
                    ((scalarSectionOnTest πG p T t ⋙ (a.app ⟨op T⟩).toFunctor).obj z)) ≫
                (π.app ⟨op T⟩).toFunctor.map ((c t).hom.app z) ≫
                scalarOverAt π p A.action A.action_over T t
                  ((inc.app ⟨op T⟩).toFunctor.obj z) ≫
                eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj z) hπG.symm)) := by
            erw [CategoryTheory.Category.id_comp]
            exact (CategoryTheory.Category.assoc _ _ _).symm
        _ = ((eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj
                  ((scalarSectionOnTest πG p T (s * t) ⋙ (a.app ⟨op T⟩).toFunctor).obj z)) hπG) ≫
              (π.app ⟨op T⟩).toFunctor.map
                ((inc.app ⟨op T⟩).toFunctor.map ((assocIsoG s t).hom.app z))) ≫
              ((π.app ⟨op T⟩).toFunctor.map
                  ((c s).hom.app ((scalarSectionOnTest πG p T t ⋙ (a.app ⟨op T⟩).toFunctor).obj z)) ≫
                scalarOverAt π p A.action A.action_over T s
                  ((inc.app ⟨op T⟩).toFunctor.obj
                    ((scalarSectionOnTest πG p T t ⋙ (a.app ⟨op T⟩).toFunctor).obj z)) ≫
                (π.app ⟨op T⟩).toFunctor.map ((c t).hom.app z) ≫
                scalarOverAt π p A.action A.action_over T t
                  ((inc.app ⟨op T⟩).toFunctor.obj z) ≫
                eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj z) hπG.symm))) := by
            rw [hπGmap, CategoryTheory.Category.assoc]
        _ = ((eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj
                  ((scalarSectionOnTest πG p T (s * t) ⋙ (a.app ⟨op T⟩).toFunctor).obj z)) hπG) ≫
              (π.app ⟨op T⟩).toFunctor.map
                ((inc.app ⟨op T⟩).toFunctor.map ((assocIsoG s t).hom.app z))) ≫
            (π.app ⟨op T⟩).toFunctor.map
              ((c s).hom.app ((scalarSectionOnTest πG p T t ⋙ (a.app ⟨op T⟩).toFunctor).obj z))) ≫
              (((scalarOverAt π p A.action A.action_over T s
                  ((inc.app ⟨op T⟩).toFunctor.obj
                    ((scalarSectionOnTest πG p T t ⋙ (a.app ⟨op T⟩).toFunctor).obj z)) ≫
                (π.app ⟨op T⟩).toFunctor.map ((c t).hom.app z)) ≫
                scalarOverAt π p A.action A.action_over T t
                  ((inc.app ⟨op T⟩).toFunctor.obj z)) ≫
                eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj z) hπG.symm)) := by
            simp only [CategoryTheory.Category.assoc]
        _ = ((eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj
                  ((scalarSectionOnTest πG p T (s * t) ⋙ (a.app ⟨op T⟩).toFunctor).obj z)) hπG) ≫
              (π.app ⟨op T⟩).toFunctor.map
                ((inc.app ⟨op T⟩).toFunctor.map ((assocIsoG s t).hom.app z))) ≫
            (π.app ⟨op T⟩).toFunctor.map
              ((c s).hom.app ((scalarSectionOnTest πG p T t ⋙ (a.app ⟨op T⟩).toFunctor).obj z))) ≫
              ((((π.app ⟨op T⟩).toFunctor.map ((A.m T s).map ((c t).hom.app z)) ≫
                scalarOverAt π p A.action A.action_over T s ((A.m T t).obj
                  ((inc.app ⟨op T⟩).toFunctor.obj z))) ≫
                scalarOverAt π p A.action A.action_over T t
                  ((inc.app ⟨op T⟩).toFunctor.obj z)) ≫
                eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj z) hπG.symm)) := by
            erw [← hnatAct s ((c t).hom.app z)]
            exact rfl
        _ = (eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj
                  ((scalarSectionOnTest πG p T (s * t) ⋙ (a.app ⟨op T⟩).toFunctor).obj z)) hπG) ≫
              ((π.app ⟨op T⟩).toFunctor.map
                  ((inc.app ⟨op T⟩).toFunctor.map ((assocIsoG s t).hom.app z)) ≫
                ((π.app ⟨op T⟩).toFunctor.map
                  ((c s).hom.app ((scalarSectionOnTest πG p T t ⋙ (a.app ⟨op T⟩).toFunctor).obj z)) ≫
                  (π.app ⟨op T⟩).toFunctor.map ((A.m T s).map ((c t).hom.app z))))) ≫
              ((scalarOverAt π p A.action A.action_over T s ((A.m T t).obj
                  ((inc.app ⟨op T⟩).toFunctor.obj z)) ≫
                scalarOverAt π p A.action A.action_over T t
                  ((inc.app ⟨op T⟩).toFunctor.obj z)) ≫
                eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj z) hπG.symm)) := by
            simp only [CategoryTheory.Category.assoc]
        _ = (eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj
                  ((scalarSectionOnTest πG p T (s * t) ⋙ (a.app ⟨op T⟩).toFunctor).obj z)) hπG) ≫
              (π.app ⟨op T⟩).toFunctor.map
                ((c (s * t)).hom.app z ≫
                  (A.assocIso T s t).hom.app ((inc.app ⟨op T⟩).toFunctor.obj z))) ≫
              ((scalarOverAt π p A.action A.action_over T s ((A.m T t).obj
                  ((inc.app ⟨op T⟩).toFunctor.obj z)) ≫
                scalarOverAt π p A.action A.action_over T t
                  ((inc.app ⟨op T⟩).toFunctor.obj z)) ≫
                eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj z) hπG.symm)) := by
            rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
              ← hmulEq s t z]
        _ = (eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj
                  ((scalarSectionOnTest πG p T (s * t) ⋙ (a.app ⟨op T⟩).toFunctor).obj z)) hπG) ≫
              ((π.app ⟨op T⟩).toFunctor.map ((c (s * t)).hom.app z) ≫
                (π.app ⟨op T⟩).toFunctor.map
                  ((A.assocIso T s t).hom.app ((inc.app ⟨op T⟩).toFunctor.obj z)))) ≫
              ((scalarOverAt π p A.action A.action_over T s ((A.m T t).obj
                  ((inc.app ⟨op T⟩).toFunctor.obj z)) ≫
                scalarOverAt π p A.action A.action_over T t
                  ((inc.app ⟨op T⟩).toFunctor.obj z)) ≫
                eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj z) hπG.symm)) := by
            rw [CategoryTheory.Functor.map_comp]
        _ = eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj
                  ((scalarSectionOnTest πG p T (s * t) ⋙ (a.app ⟨op T⟩).toFunctor).obj z)) hπG) ≫
              (π.app ⟨op T⟩).toFunctor.map ((c (s * t)).hom.app z) ≫
              ((π.app ⟨op T⟩).toFunctor.map
                  ((A.assocIso T s t).hom.app ((inc.app ⟨op T⟩).toFunctor.obj z)) ≫
                scalarOverAt π p A.action A.action_over T s ((A.m T t).obj
                  ((inc.app ⟨op T⟩).toFunctor.obj z)) ≫
                scalarOverAt π p A.action A.action_over T t
                  ((inc.app ⟨op T⟩).toFunctor.obj z)) ≫
              eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj z) hπG.symm) := by
            simp only [CategoryTheory.Category.assoc]
        _ = eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj
                  ((scalarSectionOnTest πG p T (s * t) ⋙ (a.app ⟨op T⟩).toFunctor).obj z)) hπG) ≫
              (π.app ⟨op T⟩).toFunctor.map ((c (s * t)).hom.app z) ≫
              scalarOverAt π p A.action A.action_over T (s * t)
                ((inc.app ⟨op T⟩).toFunctor.obj z) ≫
              eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj z) hπG.symm) := by
            rw [hAmbMul s t ((inc.app ⟨op T⟩).toFunctor.obj z)]
        _ = scalarOverAt πG p a o T (s * t) z := by rw [hbase (s * t) z]

    exact keyMul s t z


end HodgeAtoms.IntrinsicConeDescent
