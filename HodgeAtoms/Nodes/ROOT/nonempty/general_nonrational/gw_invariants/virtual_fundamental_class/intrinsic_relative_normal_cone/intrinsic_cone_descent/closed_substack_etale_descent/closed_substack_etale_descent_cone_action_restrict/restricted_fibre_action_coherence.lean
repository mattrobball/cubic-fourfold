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
/-- The two unit triangles for a restricted action on one test fibre: given
abstract lifted scalar functors `mG` on the fibre of `Y` at `T`, an inclusion
comparison `c` with the ambient scalar functors `A.m T s`, and fixed unit and
multiplication comparisons for `mG` whose images under the inclusion are
exactly the unit and product image equations of
`restrictedFibreActionIsos`, the two unit triangles hold for `mG` at `T`. No
coherence for `mG` is assumed. -/
theorem restrictedFibreAction_coherence {S : Scheme.{u}} {X Z : StackInGroupoids.{u}}
    (p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    {Y : StackInGroupoids.{u}} (inc : Y.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hinc : ∀ T : Scheme.{u}, (inc.app ⟨op T⟩).toFunctor.FullyFaithful)
    (A : PointedContractingA1Action X Z π p)
    (T : Scheme.{u})
    (mG : Γ(T, ⊤) → fibre(Y, T) ⥤ fibre(Y, T))
    (c : ∀ s : Γ(T, ⊤), mG s ⋙ (inc.app ⟨op T⟩).toFunctor ≅
      (inc.app ⟨op T⟩).toFunctor ⋙ A.m T s)
    (unitIsoG : 𝟭 (fibre(Y, T)) ≅ mG 1)
    (assocIsoG : ∀ s t : Γ(T, ⊤), mG (s * t) ≅ mG t ⋙ mG s)
    (hunitEq : ∀ z : fibre(Y, T),
      (inc.app ⟨op T⟩).toFunctor.map ((unitIsoG).hom.app z) ≫
          (c 1).hom.app z =
        (A.unitIso T).hom.app ((inc.app ⟨op T⟩).toFunctor.obj z))
    (hmulEq : ∀ (s t : Γ(T, ⊤)) (z : fibre(Y, T)),
      (c (s * t)).hom.app z ≫
          (A.assocIso T s t).hom.app ((inc.app ⟨op T⟩).toFunctor.obj z) =
        (inc.app ⟨op T⟩).toFunctor.map ((assocIsoG s t).hom.app z) ≫
          (c s).hom.app ((mG t).obj z) ≫ (A.m T s).map ((c t).hom.app z)) :
    (∀ (s : Γ(T, ⊤)) (z : fibre(Y, T)),
      (assocIsoG 1 s).hom.app z ≫ (unitIsoG).inv.app ((mG s).obj z) =
        eqToHom (congrArg (fun q => (mG q).obj z) (one_mul s))) ∧
    (∀ (s : Γ(T, ⊤)) (z : fibre(Y, T)),
      (assocIsoG s 1).hom.app z ≫ (mG s).map ((unitIsoG).inv.app z) =
        eqToHom (congrArg (fun q => (mG q).obj z) (mul_one s))) := by
  have htransport : ∀ {s t : Γ(T, ⊤)} (h : s = t) (z : fibre(Y, T)),
      (inc.app ⟨op T⟩).toFunctor.map
          (eqToHom (congrArg (fun q => (mG q).obj z) h)) ≫ (c t).hom.app z =
        (c s).hom.app z ≫
          eqToHom (congrArg (fun q => (A.m T q).obj
            ((inc.app ⟨op T⟩).toFunctor.obj z)) h) := by
    intro s t h z
    cases h
    simp
  have hOuterA : ∀ (s : Γ(T, ⊤)) (zZ : fibre(Z, T)),
      (A.assocIso T 1 s).hom.app zZ ≫
          (A.unitIso T).inv.app ((A.m T s).obj zZ) =
        eqToHom (congrArg (fun q => (A.m T q).obj zZ) (one_mul s)) :=
    A.coherence.2.2.2.1 T
  have hInnerA : ∀ (s : Γ(T, ⊤)) (zZ : fibre(Z, T)),
      (A.assocIso T s 1).hom.app zZ ≫ (A.m T s).map ((A.unitIso T).inv.app zZ) =
        eqToHom (congrArg (fun q => (A.m T q).obj zZ) (mul_one s)) :=
    A.coherence.2.2.2.2.1 T
  have hAmbInv : ∀ wZ : fibre(Z, T),
      (A.unitIso T).inv.app wZ ≫ (A.unitIso T).hom.app wZ = 𝟙 _ := by
    intro wZ
    simp
  have hunitInvEq : ∀ x : fibre(Y, T),
      (inc.app ⟨op T⟩).toFunctor.map ((unitIsoG).inv.app x) ≫
          (A.unitIso T).hom.app ((inc.app ⟨op T⟩).toFunctor.obj x) =
        (c 1).hom.app x := by
    intro x
    have hinv : (unitIsoG).inv.app x ≫ (unitIsoG).hom.app x =
        𝟙 ((mG 1).obj x) := by
      have h := congrArg (fun η => η.app x) (unitIsoG).inv_hom_id
      simpa using h
    calc (inc.app ⟨op T⟩).toFunctor.map ((unitIsoG).inv.app x) ≫
            (A.unitIso T).hom.app ((inc.app ⟨op T⟩).toFunctor.obj x)
        = (inc.app ⟨op T⟩).toFunctor.map ((unitIsoG).inv.app x) ≫
            ((inc.app ⟨op T⟩).toFunctor.map ((unitIsoG).hom.app x) ≫
              (c 1).hom.app x) := by
          rw [hunitEq x]
      _ = ((inc.app ⟨op T⟩).toFunctor.map ((unitIsoG).inv.app x) ≫
            (inc.app ⟨op T⟩).toFunctor.map ((unitIsoG).hom.app x)) ≫
            (c 1).hom.app x := (CategoryTheory.Category.assoc _ _ _).symm
      _ = (c 1).hom.app x := by
          rw [← CategoryTheory.Functor.map_comp, hinv,
            CategoryTheory.Functor.map_id, CategoryTheory.Category.id_comp]
  have hnatc : ∀ (q : Γ(T, ⊤)) {x y : fibre(Y, T)} (f : x ⟶ y),
      (inc.app ⟨op T⟩).toFunctor.map ((mG q).map f) ≫ (c q).hom.app y =
        (c q).hom.app x ≫
          (A.m T q).map ((inc.app ⟨op T⟩).toFunctor.map f) := by
    intro q x y f
    simpa using (c q).hom.naturality f
  refine ⟨fun s z => ?_, fun s z => ?_⟩
  · apply (hinc T).map_injective
    show (inc.app ⟨op T⟩).toFunctor.map
        ((assocIsoG 1 s).hom.app z ≫ (unitIsoG).inv.app ((mG s).obj z)) =
      (inc.app ⟨op T⟩).toFunctor.map
        (eqToHom (congrArg (fun q => (mG q).obj z) (one_mul s)))
    have hUhcs : (A.unitIso T).hom.app
          ((inc.app ⟨op T⟩).toFunctor.obj ((mG s).obj z)) ≫
          (A.m T 1).map ((c s).hom.app z) =
        (c s).hom.app z ≫ (A.unitIso T).hom.app
          ((A.m T s).obj ((inc.app ⟨op T⟩).toFunctor.obj z)) := by
      simpa [PointedContractingA1Action.m] using
        ((A.unitIso T).hom.naturality ((c s).hom.app z)).symm
    have heqUh : eqToHom (congrArg (fun q => (A.m T q).obj
            ((inc.app ⟨op T⟩).toFunctor.obj z)) (one_mul s)) ≫
          (A.unitIso T).hom.app
            ((A.m T s).obj ((inc.app ⟨op T⟩).toFunctor.obj z)) =
        (A.assocIso T 1 s).hom.app ((inc.app ⟨op T⟩).toFunctor.obj z) := by
      calc eqToHom (congrArg (fun q => (A.m T q).obj
              ((inc.app ⟨op T⟩).toFunctor.obj z)) (one_mul s)) ≫
              (A.unitIso T).hom.app
                ((A.m T s).obj ((inc.app ⟨op T⟩).toFunctor.obj z))
          = ((A.assocIso T 1 s).hom.app
              ((inc.app ⟨op T⟩).toFunctor.obj z) ≫
              (A.unitIso T).inv.app
                ((A.m T s).obj ((inc.app ⟨op T⟩).toFunctor.obj z))) ≫
              (A.unitIso T).hom.app
                ((A.m T s).obj ((inc.app ⟨op T⟩).toFunctor.obj z)) := by
            rw [hOuterA s ((inc.app ⟨op T⟩).toFunctor.obj z)]
        _ = (A.assocIso T 1 s).hom.app
              ((inc.app ⟨op T⟩).toFunctor.obj z) ≫
              ((A.unitIso T).inv.app
                ((A.m T s).obj ((inc.app ⟨op T⟩).toFunctor.obj z)) ≫
                (A.unitIso T).hom.app
                  ((A.m T s).obj ((inc.app ⟨op T⟩).toFunctor.obj z))) :=
            CategoryTheory.Category.assoc _ _ _
        _ = (A.assocIso T 1 s).hom.app
              ((inc.app ⟨op T⟩).toFunctor.obj z) := by
            erw [hAmbInv ((A.m T s).obj ((inc.app ⟨op T⟩).toFunctor.obj z)),
              CategoryTheory.Category.comp_id]
    have hLhs : (inc.app ⟨op T⟩).toFunctor.map
          ((assocIsoG 1 s).hom.app z ≫ (unitIsoG).inv.app ((mG s).obj z)) ≫
          ((A.unitIso T).hom.app
            ((inc.app ⟨op T⟩).toFunctor.obj ((mG s).obj z)) ≫
            (A.m T 1).map ((c s).hom.app z)) =
        (c (1 * s)).hom.app z ≫
          (A.assocIso T 1 s).hom.app ((inc.app ⟨op T⟩).toFunctor.obj z) := by
      calc (inc.app ⟨op T⟩).toFunctor.map
              ((assocIsoG 1 s).hom.app z ≫ (unitIsoG).inv.app ((mG s).obj z)) ≫
              ((A.unitIso T).hom.app
                ((inc.app ⟨op T⟩).toFunctor.obj ((mG s).obj z)) ≫
                (A.m T 1).map ((c s).hom.app z))
          = ((inc.app ⟨op T⟩).toFunctor.map
                ((assocIsoG 1 s).hom.app z) ≫
              ((inc.app ⟨op T⟩).toFunctor.map
                  ((unitIsoG).inv.app ((mG s).obj z)) ≫
                (A.unitIso T).hom.app
                  ((inc.app ⟨op T⟩).toFunctor.obj ((mG s).obj z)))) ≫
              (A.m T 1).map ((c s).hom.app z) := by
            simp only [CategoryTheory.Functor.map_comp, CategoryTheory.Category.assoc]
        _ = ((inc.app ⟨op T⟩).toFunctor.map
                ((assocIsoG 1 s).hom.app z) ≫
              (c 1).hom.app ((mG s).obj z)) ≫
              (A.m T 1).map ((c s).hom.app z) := by
            rw [hunitInvEq ((mG s).obj z)]
        _ = (inc.app ⟨op T⟩).toFunctor.map
                ((assocIsoG 1 s).hom.app z) ≫
              (c 1).hom.app ((mG s).obj z) ≫
              (A.m T 1).map ((c s).hom.app z) := by
            simp only [CategoryTheory.Category.assoc]
        _ = (c (1 * s)).hom.app z ≫
              (A.assocIso T 1 s).hom.app
                ((inc.app ⟨op T⟩).toFunctor.obj z) := by
            rw [← hmulEq 1 s z]
    have hRhs : (inc.app ⟨op T⟩).toFunctor.map
          (eqToHom (congrArg (fun q => (mG q).obj z) (one_mul s))) ≫
          ((A.unitIso T).hom.app
            ((inc.app ⟨op T⟩).toFunctor.obj ((mG s).obj z)) ≫
            (A.m T 1).map ((c s).hom.app z)) =
        (c (1 * s)).hom.app z ≫
          (A.assocIso T 1 s).hom.app ((inc.app ⟨op T⟩).toFunctor.obj z) := by
      calc (inc.app ⟨op T⟩).toFunctor.map
              (eqToHom (congrArg (fun q => (mG q).obj z) (one_mul s))) ≫
              ((A.unitIso T).hom.app
                ((inc.app ⟨op T⟩).toFunctor.obj ((mG s).obj z)) ≫
                (A.m T 1).map ((c s).hom.app z))
          = (inc.app ⟨op T⟩).toFunctor.map
                (eqToHom (congrArg (fun q => (mG q).obj z) (one_mul s))) ≫
              ((c s).hom.app z ≫ (A.unitIso T).hom.app
                ((A.m T s).obj ((inc.app ⟨op T⟩).toFunctor.obj z))) := by
            rw [hUhcs]
        _ = ((inc.app ⟨op T⟩).toFunctor.map
                (eqToHom (congrArg (fun q => (mG q).obj z) (one_mul s))) ≫
              (c s).hom.app z) ≫
              (A.unitIso T).hom.app
                ((A.m T s).obj ((inc.app ⟨op T⟩).toFunctor.obj z)) := by
            simp only [CategoryTheory.Category.assoc]
        _ = ((c (1 * s)).hom.app z ≫
              eqToHom (congrArg (fun q => (A.m T q).obj
                ((inc.app ⟨op T⟩).toFunctor.obj z)) (one_mul s))) ≫
              (A.unitIso T).hom.app
                ((A.m T s).obj ((inc.app ⟨op T⟩).toFunctor.obj z)) := by
            rw [htransport (one_mul s) z]
        _ = (c (1 * s)).hom.app z ≫
              (eqToHom (congrArg (fun q => (A.m T q).obj
                  ((inc.app ⟨op T⟩).toFunctor.obj z)) (one_mul s)) ≫
                (A.unitIso T).hom.app
                  ((A.m T s).obj ((inc.app ⟨op T⟩).toFunctor.obj z))) := by
            simp only [CategoryTheory.Category.assoc]
        _ = (c (1 * s)).hom.app z ≫
              (A.assocIso T 1 s).hom.app
                ((inc.app ⟨op T⟩).toFunctor.obj z) := by
            rw [heqUh]
    refine (CategoryTheory.cancel_mono
      ((A.unitIso T).hom.app
        ((inc.app ⟨op T⟩).toFunctor.obj ((mG s).obj z)) ≫
        (A.m T 1).map ((c s).hom.app z))).mp ?_
    rw [hLhs, hRhs]
  · apply (hinc T).map_injective
    show (inc.app ⟨op T⟩).toFunctor.map
        ((assocIsoG s 1).hom.app z ≫ (mG s).map ((unitIsoG).inv.app z)) =
      (inc.app ⟨op T⟩).toFunctor.map
        (eqToHom (congrArg (fun q => (mG q).obj z) (mul_one s)))
    have heqMsUh : eqToHom (congrArg (fun q => (A.m T q).obj
            ((inc.app ⟨op T⟩).toFunctor.obj z)) (mul_one s)) ≫
          (A.m T s).map ((A.unitIso T).hom.app
            ((inc.app ⟨op T⟩).toFunctor.obj z)) =
        (A.assocIso T s 1).hom.app ((inc.app ⟨op T⟩).toFunctor.obj z) := by
      calc eqToHom (congrArg (fun q => (A.m T q).obj
              ((inc.app ⟨op T⟩).toFunctor.obj z)) (mul_one s)) ≫
              (A.m T s).map ((A.unitIso T).hom.app
                ((inc.app ⟨op T⟩).toFunctor.obj z))
          = ((A.assocIso T s 1).hom.app
                ((inc.app ⟨op T⟩).toFunctor.obj z) ≫
              (A.m T s).map ((A.unitIso T).inv.app
                ((inc.app ⟨op T⟩).toFunctor.obj z))) ≫
              (A.m T s).map ((A.unitIso T).hom.app
                ((inc.app ⟨op T⟩).toFunctor.obj z)) := by
            rw [hInnerA s ((inc.app ⟨op T⟩).toFunctor.obj z)]
        _ = (A.assocIso T s 1).hom.app
              ((inc.app ⟨op T⟩).toFunctor.obj z) ≫
              ((A.m T s).map ((A.unitIso T).inv.app
                  ((inc.app ⟨op T⟩).toFunctor.obj z)) ≫
                (A.m T s).map ((A.unitIso T).hom.app
                  ((inc.app ⟨op T⟩).toFunctor.obj z))) :=
            CategoryTheory.Category.assoc _ _ _
        _ = (A.assocIso T s 1).hom.app
              ((inc.app ⟨op T⟩).toFunctor.obj z) ≫
              (A.m T s).map ((A.unitIso T).inv.app
                  ((inc.app ⟨op T⟩).toFunctor.obj z) ≫
                (A.unitIso T).hom.app
                  ((inc.app ⟨op T⟩).toFunctor.obj z)) := by
            rw [← CategoryTheory.Functor.map_comp]
        _ = (A.assocIso T s 1).hom.app
              ((inc.app ⟨op T⟩).toFunctor.obj z) := by
            erw [hAmbInv ((inc.app ⟨op T⟩).toFunctor.obj z),
              CategoryTheory.Functor.map_id, CategoryTheory.Category.comp_id]
    have hLhs : (inc.app ⟨op T⟩).toFunctor.map
          ((assocIsoG s 1).hom.app z ≫ (mG s).map ((unitIsoG).inv.app z)) ≫
          ((c s).hom.app z ≫ (A.m T s).map ((A.unitIso T).hom.app
            ((inc.app ⟨op T⟩).toFunctor.obj z))) =
        (c (s * 1)).hom.app z ≫
          (A.assocIso T s 1).hom.app ((inc.app ⟨op T⟩).toFunctor.obj z) := by
      calc (inc.app ⟨op T⟩).toFunctor.map
              ((assocIsoG s 1).hom.app z ≫ (mG s).map ((unitIsoG).inv.app z)) ≫
              ((c s).hom.app z ≫ (A.m T s).map ((A.unitIso T).hom.app
                ((inc.app ⟨op T⟩).toFunctor.obj z)))
          = ((inc.app ⟨op T⟩).toFunctor.map
                ((assocIsoG s 1).hom.app z) ≫
              ((inc.app ⟨op T⟩).toFunctor.map
                  ((mG s).map ((unitIsoG).inv.app z)) ≫ (c s).hom.app z)) ≫
              (A.m T s).map ((A.unitIso T).hom.app
                ((inc.app ⟨op T⟩).toFunctor.obj z)) := by
            simp only [CategoryTheory.Functor.map_comp, CategoryTheory.Category.assoc]
        _ = ((inc.app ⟨op T⟩).toFunctor.map
                ((assocIsoG s 1).hom.app z) ≫
              ((c s).hom.app ((mG 1).obj z) ≫
                (A.m T s).map ((inc.app ⟨op T⟩).toFunctor.map
                  ((unitIsoG).inv.app z)))) ≫
              (A.m T s).map ((A.unitIso T).hom.app
                ((inc.app ⟨op T⟩).toFunctor.obj z)) := by
            erw [hnatc s ((unitIsoG).inv.app z)]
        _ = ((inc.app ⟨op T⟩).toFunctor.map
                ((assocIsoG s 1).hom.app z) ≫
              (c s).hom.app ((mG 1).obj z)) ≫
              ((A.m T s).map ((inc.app ⟨op T⟩).toFunctor.map
                  ((unitIsoG).inv.app z)) ≫
                (A.m T s).map ((A.unitIso T).hom.app
                  ((inc.app ⟨op T⟩).toFunctor.obj z))) := by
            simp only [CategoryTheory.Category.assoc]
        _ = ((inc.app ⟨op T⟩).toFunctor.map
                ((assocIsoG s 1).hom.app z) ≫
              (c s).hom.app ((mG 1).obj z)) ≫
              (A.m T s).map ((c 1).hom.app z) := by
            rw [← CategoryTheory.Functor.map_comp, hunitInvEq z]
        _ = (inc.app ⟨op T⟩).toFunctor.map
                ((assocIsoG s 1).hom.app z) ≫
              (c s).hom.app ((mG 1).obj z) ≫
              (A.m T s).map ((c 1).hom.app z) := by
            simp only [CategoryTheory.Category.assoc]
        _ = (c (s * 1)).hom.app z ≫
              (A.assocIso T s 1).hom.app
                ((inc.app ⟨op T⟩).toFunctor.obj z) := by
            rw [← hmulEq s 1 z]
    have hRhs : (inc.app ⟨op T⟩).toFunctor.map
          (eqToHom (congrArg (fun q => (mG q).obj z) (mul_one s))) ≫
          ((c s).hom.app z ≫ (A.m T s).map ((A.unitIso T).hom.app
            ((inc.app ⟨op T⟩).toFunctor.obj z))) =
        (c (s * 1)).hom.app z ≫
          (A.assocIso T s 1).hom.app ((inc.app ⟨op T⟩).toFunctor.obj z) := by
      calc (inc.app ⟨op T⟩).toFunctor.map
              (eqToHom (congrArg (fun q => (mG q).obj z) (mul_one s))) ≫
              ((c s).hom.app z ≫ (A.m T s).map ((A.unitIso T).hom.app
                ((inc.app ⟨op T⟩).toFunctor.obj z)))
          = ((inc.app ⟨op T⟩).toFunctor.map
                (eqToHom (congrArg (fun q => (mG q).obj z) (mul_one s))) ≫
              (c s).hom.app z) ≫
              (A.m T s).map ((A.unitIso T).hom.app
                ((inc.app ⟨op T⟩).toFunctor.obj z)) := by
            simp only [CategoryTheory.Category.assoc]
        _ = ((c (s * 1)).hom.app z ≫
              eqToHom (congrArg (fun q => (A.m T q).obj
                ((inc.app ⟨op T⟩).toFunctor.obj z)) (mul_one s))) ≫
              (A.m T s).map ((A.unitIso T).hom.app
                ((inc.app ⟨op T⟩).toFunctor.obj z)) := by
            rw [htransport (mul_one s) z]
        _ = (c (s * 1)).hom.app z ≫
              (eqToHom (congrArg (fun q => (A.m T q).obj
                  ((inc.app ⟨op T⟩).toFunctor.obj z)) (mul_one s)) ≫
                (A.m T s).map ((A.unitIso T).hom.app
                  ((inc.app ⟨op T⟩).toFunctor.obj z))) := by
            simp only [CategoryTheory.Category.assoc]
        _ = (c (s * 1)).hom.app z ≫
              (A.assocIso T s 1).hom.app
                ((inc.app ⟨op T⟩).toFunctor.obj z) := by
            rw [heqMsUh]
    refine (CategoryTheory.cancel_mono
      ((c s).hom.app z ≫ (A.m T s).map ((A.unitIso T).hom.app
        ((inc.app ⟨op T⟩).toFunctor.obj z)))).mp ?_
    rw [hLhs, hRhs]


end HodgeAtoms.IntrinsicConeDescent
