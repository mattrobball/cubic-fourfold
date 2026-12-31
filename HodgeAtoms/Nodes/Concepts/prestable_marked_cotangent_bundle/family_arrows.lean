module

public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.family_hom_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_aux.api

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open HodgeAtoms.Stack.MarkedCurveSections

namespace HodgeAtoms.Stack

universe u

variable {n : ℕ}


/-- The total-space maps of arrows of the stack of marked curves are cartesian
over the test maps and preserve all markings. -/
@[blueprint "HodgeAtoms.Stack.markedFamilyBaseMap_cartesian"]
theorem markedFamilyBaseMap_cartesian {x y : (markedCurveStack.{u} n).CoGrothendieck}
    (t : x ⟶ y) :
    let f := (familyHom t.fiber).left.hom ≫
      pullback.fst (familyOf y.fiber).space.hom.hom (yoneda.map t.base)
    IsPullback f (familyOf x.fiber).space.hom.hom (familyOf y.fiber).space.hom.hom
      (yoneda.map t.base) ∧
    ∀ j, ((familyOf x.fiber).marking j).hom ≫ f =
      yoneda.map t.base ≫ ((familyOf y.fiber).marking j).hom := by
  intro f
  let Y := ((markedCurveStack n).map t.base.op.toLoc).toFunctor.obj y.fiber
  let e : familyOf x.fiber ≅ familyOf (T := x.base) Y :=
    ((ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op x.base⟩)).map t.fiber).hom.iso
  let i : (familyOf x.fiber).space.left.obj ≅ (familyOf (T := x.base) Y).space.left.obj :=
    { hom := e.hom.1.left.hom
      inv := e.inv.1.left.hom
      hom_inv_id := congrArg (fun r => r.1.left.hom) e.hom_inv_id
      inv_hom_id := congrArg (fun r => r.1.left.hom) e.inv_hom_id }
  have hs : i.hom ≫ pullback.snd (familyOf y.fiber).space.hom.hom (yoneda.map t.base) =
      (familyOf x.fiber).space.hom.hom := congrArg (·.hom) (Over.w e.hom.1)
  constructor
  · refine IsPullback.of_iso_pullback ⟨?_⟩ i rfl hs
    change (i.hom ≫ pullback.fst (familyOf y.fiber).space.hom.hom (yoneda.map t.base)) ≫ _ = _
    erw [Category.assoc, pullback.condition, ← Category.assoc, hs]
    rfl
  · intro j
    have he : ((familyOf x.fiber).marking j).hom ≫ i.hom =
        ((familyOf (T := x.base) Y).marking j).hom := congrArg (·.hom) (e.hom.2 j)
    change _ ≫ i.hom ≫ pullback.fst _ _ = _
    erw [← Category.assoc, he]
    exact pullback.lift_fst _ _ _

/-- The map on represented total spaces respects composition of stack arrows. -/
@[blueprint "HodgeAtoms.Stack.markedFamilyBaseMap_comp"]
theorem markedFamilyBaseMap_comp {x y z : (markedCurveStack.{u} n).CoGrothendieck}
    (s : x ⟶ y) (t : y ⟶ z) :
    (familyHom (s ≫ t).fiber).left.hom ≫
        pullback.fst (familyOf z.fiber).space.hom.hom (yoneda.map (s ≫ t).base) =
      ((familyHom s.fiber).left.hom ≫
        pullback.fst (familyOf y.fiber).space.hom.hom (yoneda.map s.base)) ≫
      (familyHom t.fiber).left.hom ≫
        pullback.fst (familyOf z.fiber).space.hom.hom (yoneda.map t.base) := by
  let F := markedCurveStack.{u} n
  let e := F.mapComp t.base.op.toLoc s.base.op.toLoc
  let u := e.hom.toNatTrans.app z.fiber
  let v := e.inv.toNatTrans.app z.fiber
  have hvu : v ≫ u = 𝟙 _ := congrArg (fun h => h.toNatTrans.app z.fiber) e.inv_hom_id
  have h := familyHom_mapCompHom_fst n t.base s.base (s ≫ t).base rfl rfl z.fiber
  erw [Pseudofunctor.mapComp'_eq_mapComp] at h
  have hi := familyHom_comp_left_hom_aux v u
  rw [hvu, familyHom_id_left_hom_aux] at hi
  let w := (F.map s.base.op.toLoc).toFunctor.map t.fiber
  change (familyHom (s.fiber ≫ w ≫ v)).left.hom ≫ _ = _
  have aux {C : Type (u+1)} [Category.{u+1} C] {A B D E G K Q : C}
      (a : A ⟶ B) (b : B ⟶ D) (c : D ⟶ E) (d : E ⟶ D) (p : D ⟶ G) (q : G ⟶ K)
      (m : E ⟶ K) (w : B ⟶ Q) (r : Q ⟶ G)
      (h₁ : d ≫ p ≫ q = m) (h₂ : c ≫ d = 𝟙 _) (h₃ : b ≫ p = w ≫ r) :
      (a ≫ b ≫ c) ≫ m = (a ≫ w) ≫ r ≫ q := by
    rw [← h₁, Category.assoc, Category.assoc b, ← Category.assoc c,
      h₂, Category.id_comp, ← Category.assoc b, h₃, Category.assoc, Category.assoc]
  have hsf := familyHom_comp_left_hom_aux s.fiber (w ≫ v)
  have hwv := familyHom_comp_left_hom_aux w v
  have eq := hsf.trans (congrArg ((familyHom s.fiber).left.hom ≫ ·) hwv)
  refine (congrArg (· ≫ pullback.fst (familyOf z.fiber).space.hom.hom
    (yoneda.map (s ≫ t).base)) eq).trans ?_
  exact aux (familyHom s.fiber).left.hom (familyHom w).left.hom (familyHom v).left.hom
    (familyHom u).left.hom _ _ _ _ _ h hi.symm (familyHom_restrict_fst n s.base t.fiber)

/-- The identity stack arrow acts identically on the total curve. -/
@[blueprint "HodgeAtoms.Stack.markedFamilyBaseMap_id"]
theorem markedFamilyBaseMap_id (x : (markedCurveStack.{u} n).CoGrothendieck) :
    let t : x ⟶ x := 𝟙 x
    (familyHom t.fiber).left.hom ≫
      pullback.fst (familyOf x.fiber).space.hom.hom (yoneda.map t.base) = 𝟙 _ := by
  intro t
  let p := (familyHom t.fiber).left.hom ≫
      pullback.fst (familyOf x.fiber).space.hom.hom (yoneda.map t.base)
  have : IsIso p := (markedFamilyBaseMap_cartesian (𝟙 x)).1.isIso_fst_of_isIso (by
    change IsIso (yoneda.map (𝟙 x.base)); infer_instance)
  have h := markedFamilyBaseMap_comp (𝟙 x) (𝟙 x)
  rw [Category.id_comp] at h
  exact (cancel_epi p).mp (h.symm.trans (Category.comp_id p).symm)

end HodgeAtoms.Stack
