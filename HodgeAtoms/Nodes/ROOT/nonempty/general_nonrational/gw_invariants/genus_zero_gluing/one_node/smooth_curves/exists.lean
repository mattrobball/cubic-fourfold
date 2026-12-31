module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.nodal_deformations_and_dimension.universal_stable_marked_curve_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.relative_dimension.moduli_dimension_induction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.smooth_curves.equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.smooth_curves.base
public import HodgeAtoms.Nodes.def.stack_layer.users.concepts.universal_stable_marked_curve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.ambient

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] CategoryTheory.uliftCategory
attribute [local instance] strongTransCategory
set_option backward.isDefEq.respectTransparency false


local notation "S" => Spec (CommRingCat.of ℂ)

/-- The total scheme of the stable family represents the pulled-back chart.
Its dimension follows from the extra-mark description. -/
theorem universalCurveChart_exists {B C : StackOver S}
    (π : StackInGroupoids.Hom C.X B.X) (hπ : π.vcomp B.toBase = C.toBase)
    (M : Over S) (q : StackInGroupoids.Hom (schemeStack M.left) B.X)
    (hq : homOfStrongTrans (q.vcomp B.toBase) = yoneda.map M.hom)
    (R : SpaceRep π q) (N : Over S) (r : N.left ⟶ M.left) (hr : r ≫ M.hom = N.hom)
    (d : yoneda.obj N.left ≅ R.space) (hd : d.hom ≫ R.toBase = yoneda.map r)
    (l : ℕ) (hl : 3 ≤ l) (W : universalStableMarkedCurve N l) :
    ∃ E : Bicategory.Equivalence (schemeStack N.left).toSchPseudofunctor
        (TauCeti.Stack.twoFiberProduct.{1,0} π q),
      Smooth N.hom ∧
      homOfStrongTrans ((E.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst.{1,0} π q)).vcomp
        C.toBase) = yoneda.map N.hom ∧
      ∀ z : N.left, TauCeti.topologicalKrullDimAt N.left z =
        (((l - 3 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  obtain ⟨E, ⟨eE⟩⟩ := universalCurveChart_equiv (f := π) (t := q) (U := N.left)
    (T := M.left) R d.symm r hd
  refine ⟨E, universalStableMarkedCurve_smooth l hl N W, ?_,
    universalStableMarkedCurve_topologicalKrullDimAt l hl N W⟩
  rw [← hr]
  exact universalCurveChart_base (B := B) (C := C) π hπ q M.hom hq E r eE

end HodgeAtoms.Stack
