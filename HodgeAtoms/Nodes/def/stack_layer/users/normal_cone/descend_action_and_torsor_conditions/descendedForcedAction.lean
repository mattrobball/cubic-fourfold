module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.descend_action_and_torsor_conditions.descendedForced
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.descend_action_and_torsor_conditions.descendedForced.api

public section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C]

/-- The locally forced values are unital and associative: they are conjugates of the torsor
action. -/
@[blueprint "descended_forced_action"]
theorem descendedForcedAction (J : GrothendieckTopology C) (A : Sheaf J AddCommGrpCat.{w})
    {U : C} (R : Sieve U) (carrier : Sheaf (J.over U) (Type w))
    (localTorsor : ∀ (f : R.arrows.category),
      Sheaf.Torsor ((abelianSheafToGrpSheaf (J.over f.obj.left)).obj (A.over f.obj.left)))
    (carrierIso : ∀ (f : R.arrows.category),
      (J.overMapPullback (Type w) f.obj.hom).obj carrier ≅ (localTorsor f).sheaf)
    {Z : Over U} (hZ : R.arrows Z.hom)
    (a b : (A.over Z.left).obj.obj (op (Over.mk (𝟙 Z.left))))
    (p : carrier.obj.obj (op Z)) :
    descendedForced J A R carrier localTorsor carrierIso hZ 0 p = p ∧
      descendedForced J A R carrier localTorsor carrierIso hZ (a + b) p =
        descendedForced J A R carrier localTorsor carrierIso hZ a
          (descendedForced J A R carrier localTorsor carrierIso hZ b p) := by
  -- Abbreviations for the special isomorphism and its two restriction maps.
  have hcancel1 : ∀ x : carrier.obj.obj (op Z),
      carrier.obj.map
          (((Over.isoMk (Iso.refl Z.left) rfl) :
            (Over.map Z.hom).obj (Over.mk (𝟙 Z.left)) ≅ Z).inv.op)
        (carrier.obj.map
          (((Over.isoMk (Iso.refl Z.left) rfl) :
            (Over.map Z.hom).obj (Over.mk (𝟙 Z.left)) ≅ Z).hom.op) x) = x := by
    intro x
    rw [← Functor.map_comp_apply, ← op_comp, Iso.inv_hom_id, op_id]
    simp
  have hcancel2 : ∀ y : carrier.obj.obj
        (op ((Over.map Z.hom).obj (Over.mk (𝟙 Z.left)))),
      carrier.obj.map
          (((Over.isoMk (Iso.refl Z.left) rfl) :
            (Over.map Z.hom).obj (Over.mk (𝟙 Z.left)) ≅ Z).hom.op)
        (carrier.obj.map
          (((Over.isoMk (Iso.refl Z.left) rfl) :
            (Over.map Z.hom).obj (Over.mk (𝟙 Z.left)) ≅ Z).inv.op) y) = y := by
    intro y
    rw [← Functor.map_comp_apply, ← op_comp, Iso.hom_inv_id, op_id]
    simp
  have hψinv : ∀ x : ((J.overMapPullback (Type w) Z.hom).obj carrier).obj.obj
        (op (Over.mk (𝟙 Z.left))),
      (carrierIso (R.arrows.categoryMk Z.hom hZ)).inv.hom.app (op (Over.mk (𝟙 Z.left)))
        ((carrierIso (R.arrows.categoryMk Z.hom hZ)).hom.hom.app (op (Over.mk (𝟙 Z.left))) x) = x := by
    intro x
    have h2 : (carrierIso (R.arrows.categoryMk Z.hom hZ)).hom.hom.app
          (op (Over.mk (𝟙 Z.left))) ≫
        (carrierIso (R.arrows.categoryMk Z.hom hZ)).inv.hom.app
          (op (Over.mk (𝟙 Z.left))) = 𝟙 _ := by
      have h := congrArg (fun η => η.hom.app (op (Over.mk (𝟙 Z.left))))
        (carrierIso (R.arrows.categoryMk Z.hom hZ)).hom_inv_id
      simp only [ObjectProperty.FullSubcategory.comp_hom,
        ObjectProperty.FullSubcategory.id_hom, NatTrans.comp_app, NatTrans.id_app] at h
      exact h
    rw [← ConcreteCategory.comp_apply, h2]
    simp
  have hψ : ∀ y : (localTorsor (R.arrows.categoryMk Z.hom hZ)).sheaf.obj.obj
        (op (Over.mk (𝟙 Z.left))),
      (carrierIso (R.arrows.categoryMk Z.hom hZ)).hom.hom.app (op (Over.mk (𝟙 Z.left)))
        ((carrierIso (R.arrows.categoryMk Z.hom hZ)).inv.hom.app (op (Over.mk (𝟙 Z.left))) y) = y := by
    intro y
    have h2 : (carrierIso (R.arrows.categoryMk Z.hom hZ)).inv.hom.app
          (op (Over.mk (𝟙 Z.left))) ≫
        (carrierIso (R.arrows.categoryMk Z.hom hZ)).hom.hom.app
          (op (Over.mk (𝟙 Z.left))) = 𝟙 _ := by
      have h := congrArg (fun η => η.hom.app (op (Over.mk (𝟙 Z.left))))
        (carrierIso (R.arrows.categoryMk Z.hom hZ)).inv_hom_id
      simp only [ObjectProperty.FullSubcategory.comp_hom,
        ObjectProperty.FullSubcategory.id_hom, NatTrans.comp_app, NatTrans.id_app] at h
      exact h
    rw [← ConcreteCategory.comp_apply, h2]
    simp
  have h0 : abelianSheafToGrpSheafObjEquiv (A.over Z.left) (op (Over.mk (𝟙 Z.left)))
        (Multiplicative.ofAdd (0 : (A.over Z.left).obj.obj (op (Over.mk (𝟙 Z.left))))) = 1 := by
    simp
  have hab : abelianSheafToGrpSheafObjEquiv (A.over Z.left) (op (Over.mk (𝟙 Z.left)))
        (Multiplicative.ofAdd (a + b)) =
      abelianSheafToGrpSheafObjEquiv (A.over Z.left) (op (Over.mk (𝟙 Z.left)))
          (Multiplicative.ofAdd a) *
        abelianSheafToGrpSheafObjEquiv (A.over Z.left) (op (Over.mk (𝟙 Z.left)))
          (Multiplicative.ofAdd b) := by
    simp [map_mul]
  have hconj : ∀ (c : (localTorsor (R.arrows.categoryMk Z.hom hZ)).sheaf.obj.obj
        (op (Over.mk (𝟙 Z.left))))
      (g : ((abelianSheafToGrpSheaf (J.over Z.left)).obj (A.over Z.left)).obj.obj
        (op (Over.mk (𝟙 Z.left)))),
      (carrierIso (R.arrows.categoryMk Z.hom hZ)).hom.hom.app (op (Over.mk (𝟙 Z.left)))
        (carrier.obj.map
          (((Over.isoMk (Iso.refl Z.left) rfl) :
            (Over.map Z.hom).obj (Over.mk (𝟙 Z.left)) ≅ Z).hom.op)
          (carrier.obj.map
            (((Over.isoMk (Iso.refl Z.left) rfl) :
              (Over.map Z.hom).obj (Over.mk (𝟙 Z.left)) ≅ Z).inv.op)
            ((carrierIso (R.arrows.categoryMk Z.hom hZ)).inv.hom.app
              (op (Over.mk (𝟙 Z.left))) (g • c)))) = g • c :=
    fun c g => (congrArg _ (hcancel2 _)).trans (hψ _)
  constructor
  · rw [descendedForced_def, h0, one_smul]
    exact (congrArg _ (hψinv _)).trans (hcancel1 p)
  · simp only [descendedForced_def]
    rw [hab, mul_smul]
    exact (congrArg
      (fun t => carrier.obj.map
          (((Over.isoMk (Iso.refl Z.left) rfl) :
            (Over.map Z.hom).obj (Over.mk (𝟙 Z.left)) ≅ Z).inv.op)
        ((carrierIso (R.arrows.categoryMk Z.hom hZ)).inv.hom.app
          (op (Over.mk (𝟙 Z.left)))
          (abelianSheafToGrpSheafObjEquiv (A.over Z.left) (op (Over.mk (𝟙 Z.left)))
            (Multiplicative.ofAdd a) • t))) (hconj _ _)).symm

end HodgeAtoms.Stack
