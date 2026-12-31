module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison.base
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison.chart.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi.pointed
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison.section.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi.section.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi.section_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi.associated_diagram
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.section_family.specialize
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi.descent.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi.test.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi.test.api
import all HodgeAtoms.Nodes.def.stack_layer.grothendieck_section_functor
import all HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_precomp
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite HodgeAtoms.Stack
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map forget)
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T1" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local instance] stableMapObjectProperty_isClosed degreeStableMapProperty_isClosed


attribute [local irreducible] pointedQuotientEvaluationFunctor coherentActionUnitLabelledDiagram
attribute [local irreducible] stackActionQuotientSlicePresentation stackActionQuotientForget actionQuotientUnderlyingTestMarking

/-- On a labelled arrow, reversing the evaluated comparison recovers the
forward component followed by the forward naturality map. -/
theorem verticalLabelArrowFiber {U : Scheme.{0}} (G : Grp (Over U))
    {X Z : FppfSliceStack U} (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Z.val).action) :
    letI : ∀ b, IsGroupoid (A.action.obj b) := fun b => action_fiber_isGroupoid A X.property.1 b.as
    let T := grothSectionFunctor A.action (unopUnop _)
    let F := grothendieckPrecomp
      (CategoryTheory.Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) Z.val
    let L := Pseudofunctor.Grothendieck.map c ⋙ F
    let R := fun x : LabelledTotal A.action =>
      (⟨(L.obj (T.obj (op x))).base.unop, (L.obj (T.obj (op x))).fiber⟩ : Z.val.CoGrothendieck)
    let W := fun x : LabelledTotal A.action =>
      (⟨x.base.unop.base.unop, (c.app ⟨x.base.unop⟩).toFunctor.obj x.fiber⟩ : Z.val.CoGrothendieck)
    ∀ {x y : LabelledTotal A.action} (g : x ⟶ y),
    HEq (coGrothUnrevHom Z.property.1 (a := R x) (b := R y) (L.map (T.map g.op)))
      (show W x ⟶ W y from ⟨g.base.unop.base.unop, (c.app ⟨x.base.unop⟩).toFunctor.map g.fiber ≫
        (c.naturality g.base.unop.toLoc).hom.toNatTrans.app y.fiber⟩) := by
  intro T F L R W x y g
  refine heq_of_eq ?_
  apply coGrothRevHom_injective Z.property.1
  rw [coGrothRevHom_unrev, coGrothRevHom_eq_mk]
  refine Pseudofunctor.Grothendieck.Hom.ext _ _ rfl ?_
  refine (Category.id_comp _).trans ?_
  symm
  refine @IsIso.inv_eq_of_hom_inv_id _ _ _ _ _ ((Z.property.1 _).all_isIso _) _ ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) ((Cat.Hom.toNatIso (c.naturality _)).hom_inv_id_app_assoc _ _)).trans ?_
  refine (CategoryTheory.Functor.map_comp _ _ _).symm.trans ?_
  have : IsIso g.fiber := (action_fiber_isGroupoid A X.property.1 _).all_isIso _
  exact (congrArg _ (IsIso.hom_inv_id g.fiber)).trans (CategoryTheory.Functor.map_id _ _)

end HodgeAtoms
