module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.family_hom_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.test_map

/-!
# The total spaces of marked families as a functor

The functor on all marked families over all schemes which sends a family to the functor of points
of its total space, with its structure map and its markings.
-/

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
open MarkedCurveSections

/-- The identity of a marked family is the identity on its total space. -/
theorem familyHom_identity_left {n : ℕ} {T : Scheme.{0}} (X : Family n T) :
    (familyHom (𝟙 X)).left.hom = 𝟙 (familyOf X).space.left.obj := by
  let S := ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj ⟨op T⟩)
  exact congrArg (fun φ : S.obj X ⟶ S.obj X => φ.hom.iso.hom.1.left.hom) (S.map_id X)

/-- The functor of points of the total space of a marked family over a variable scheme. -/
abbrev familyTotal (n : ℕ) :
    (markedCurveStack.{0} n).CoGrothendieck ⥤ Scheme.{0}ᵒᵖ ⥤ Type where
  obj z := (familyOf z.fiber).space.left.obj
  map {z w} t := (familyHom t.fiber).left.hom ≫
    pullback.fst (familyOf w.fiber).space.hom.hom (AlgSpace.ofScheme.map t.base).hom
  map_id z := by
    let F := markedCurveFamilies.{0} n
    change (((ShrinkHoms.inverse (F.obj ⟨op z.base⟩)).map ((ShrinkHoms.functor (F.obj ⟨op z.base⟩)).map
      ((F.mapId ⟨op z.base⟩).inv.toNatTrans.app z.fiber))).hom.iso.hom.1.left).hom ≫ _ = _
    rw [shrinkHoms_inverse_map_functor_map]
    exact pullback.lift_fst _ _ _
  map_comp {x y z} f g := by
    let F := markedCurveStack.{0} n
    let c := (Cat.Hom.toNatIso (F.mapComp g.base.op.toLoc f.base.op.toLoc)).app z.fiber
    have hm : F.mapComp' g.base.op.toLoc f.base.op.toLoc (g.base.op.toLoc ≫ f.base.op.toLoc) rfl =
        F.mapComp g.base.op.toLoc f.base.op.toLoc := by
      rw [Pseudofunctor.mapComp'_eq_mapComp]
    have h : (familyHom c.hom).left.hom ≫
          (pullback.fst (familyOf ((F.map g.base.op.toLoc).toFunctor.obj z.fiber)).space.hom.hom
              (yoneda.map f.base) ≫
            pullback.fst (familyOf z.fiber).space.hom.hom (yoneda.map g.base)) =
        pullback.fst (familyOf z.fiber).space.hom.hom (yoneda.map (f.base ≫ g.base)) := by
      have h' := familyHom_mapCompHom_fst n g.base f.base (f.base ≫ g.base) rfl rfl z.fiber
      change (familyHom ((F.mapComp g.base.op.toLoc f.base.op.toLoc).hom.toNatTrans.app
        z.fiber)).left.hom ≫ _ = _
      rw [← hm]
      exact h'
    have h1 := familyHom_restrict_fst n f.base g.fiber
    have hi : (familyHom c.inv).left.hom ≫ (familyHom c.hom).left.hom = 𝟙 _ :=
      (familyHom_comp_left_hom c.inv c.hom).symm.trans
        ((congrArg (fun φ => (familyHom φ).left.hom) c.inv_hom_id).trans
          (familyHom_identity_left _))
    have hc : (familyHom c.inv).left.hom ≫ pullback.fst (familyOf z.fiber).space.hom.hom
          (AlgSpace.ofScheme.map (f.base ≫ g.base)).hom =
        pullback.fst (familyOf ((F.map g.base.op.toLoc).toFunctor.obj z.fiber)).space.hom.hom
            (yoneda.map f.base) ≫
          pullback.fst (familyOf z.fiber).space.hom.hom (yoneda.map g.base) :=
      (congrArg ((familyHom c.inv).left.hom ≫ ·) h.symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hi).trans (Category.id_comp _)))
    change (familyHom (f.fiber ≫ (F.map f.base.op.toLoc).toFunctor.map g.fiber ≫
      c.inv)).left.hom ≫ _ = _
    rw [familyHom_comp_left_hom, familyHom_comp_left_hom]
    refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hc).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans (Category.assoc _ _ _))

/-- The structure map of the total space. -/
def familyTotalBase (n : ℕ) :
    familyTotal n ⟶ Pseudofunctor.CoGrothendieck.forget (markedCurveStack.{0} n) ⋙ yoneda where
  app z := (familyOf z.fiber).space.hom.hom
  naturality {z w} t := by
    refine (Category.assoc _ _ _).trans ?_
    rw [pullback.condition]
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    exact congrArg (·.hom) (Over.w (familyHom t.fiber))

/-- The markings as sections of the total space. -/
def familyTotalMarking (n : ℕ) (i : Fin n) :
    Pseudofunctor.CoGrothendieck.forget (markedCurveStack.{0} n) ⋙ yoneda ⟶ familyTotal n where
  app z := ((familyOf z.fiber).marking i).hom
  naturality {z w} t := by
    have h := congrArg (·.hom) (((ShrinkHoms.inverse _).map t.fiber).hom.iso.hom.2 i)
    exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
      (pullback.lift_fst _ _ _))).symm

/-- The value of the structure map. -/
theorem familyTotalBase_app (n : ℕ) (z : (markedCurveStack.{0} n).CoGrothendieck) :
    (familyTotalBase n).app z = (familyOf z.fiber).space.hom.hom := by
  rfl

/-- The value of a marking. -/
theorem familyTotalMarking_app (n : ℕ) (i : Fin n)
    (z : (markedCurveStack.{0} n).CoGrothendieck) :
    (familyTotalMarking n i).app z = ((familyOf z.fiber).marking i).hom := by
  rfl

end HodgeAtoms.Stack
