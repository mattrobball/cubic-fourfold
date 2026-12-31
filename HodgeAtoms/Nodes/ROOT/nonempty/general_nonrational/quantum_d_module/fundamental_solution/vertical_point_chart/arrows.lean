module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.family_total
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.cartesian_arrows
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack.is_groupoid
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.test_map

/-!
# Arrows of total categories and points of total spaces
-/

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
open MarkedCurveSections

/-- Arrows in the total category of a stack in groupoids are Cartesian. -/
theorem existsUnique_coGrothendieck_arrow (X : StackInGroupoids.{0})
    {x y z : X.toSchPseudofunctor.CoGrothendieck} (c : y ⟶ z) (d : x ⟶ z)
    (f : x.base ⟶ y.base) (h : f ≫ c.base = d.base) :
    ∃! t : x ⟶ y, t.base = f ∧ t ≫ c = d := by
  have : IsIso c.fiber := (X.isGroupoid y.base).all_isIso _
  exact existsUnique_coGrothendieck_hom c d f h

/-- A point of the total space of a family is determined by its image under a map of families and
its base point. -/
theorem familyTotal_hom_ext {n : ℕ} {z w : (markedCurveStack.{0} n).CoGrothendieck} (t : z ⟶ w)
    {T : Scheme.{0}} (q q' : yoneda.obj T ⟶ (familyTotal n).obj z)
    (h : q ≫ (familyTotal n).map t = q' ≫ (familyTotal n).map t)
    (hb : q ≫ (familyTotalBase n).app z = q' ≫ (familyTotalBase n).app z) : q = q' := by
  have : IsGroupoid ((markedCurveStack.{0} n).obj ⟨op z.base⟩) := markedCurveStack_isGroupoid n _
  have hw := congrArg (·.hom) (Over.w (familyHom t.fiber))
  have hb' : q ≫ (familyOf z.fiber).space.hom.hom = q' ≫ (familyOf z.fiber).space.hom.hom := by
    rw [familyTotalBase_app] at hb
    exact hb
  have hq : q ≫ (familyHom t.fiber).left.hom = q' ≫ (familyHom t.fiber).left.hom := by
    refine pullback.hom_ext ?_ ?_
    · exact (Category.assoc _ _ _).trans (h.trans (Category.assoc _ _ _).symm)
    · exact (Category.assoc _ _ _).trans ((congrArg (q ≫ ·) hw).trans
        (hb'.trans ((congrArg (q' ≫ ·) hw).symm.trans (Category.assoc _ _ _).symm)))
  have hi : (familyHom t.fiber).left.hom ≫ (familyHom (inv t.fiber)).left.hom = 𝟙 _ :=
    (familyHom_comp_left_hom t.fiber (inv t.fiber)).symm.trans
      ((congrArg (fun φ => (familyHom φ).left.hom) (IsIso.hom_inv_id t.fiber)).trans
        (familyHom_identity_left _))
  have hq' := congrArg (· ≫ (familyHom (inv t.fiber)).left.hom) hq
  exact (Category.comp_id q).symm.trans ((congrArg (q ≫ ·) hi).symm.trans
    ((Category.assoc _ _ _).symm.trans (hq'.trans ((Category.assoc _ _ _).trans
      ((congrArg (q' ≫ ·) hi).trans (Category.comp_id q'))))))

end HodgeAtoms.Stack
