module

public import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class
import all HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.fundamental_unique
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.point_eval_fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.fundamental_chow_pushforward_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.stabilization_pullback_evaluation_cycle_helpers
import HodgeAtoms.Nodes.Concepts.smooth_closed_substack_isIso_of_surjective_points.isIso_of_forall

public section
open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option backward.isDefEq.respectTransparency false

/-- A scheme equivalence presents the Betti class of the stack fundamental
cycle as pushforward of the rational fundamental class to the coarse space. -/
theorem bigJFixed_fundamental_lift (F : SmoothProjectiveComplexVariety) (d : ℕ)
    [SmoothOfRelativeDimension d F.structureMap] [IsLocallyNoetherian F.over.left]
    [LocallyOfFiniteType (F.over.left ↘ S)]
    {G : StackOver S} (hG : IsSeparatedDMFiniteType G)
    (proper : dmFiniteTypeProperStacks.IsProperStack G)
    {M : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom G (StackOver.ofAlgSpace M))
    (hc : coarseModuliSpaceDMStack G hG.1 hG.2.1 hG.2.2 M.left π.left)
    (a : rationalChowGroup G.X (d : ℤ)) (ha : IsFundamentalRationalClass G hG d a) :
    let R : StackOver S := ⟨schemeStack F.scheme, schemeStackMap F.structureMap⟩
    ∀ (p : StackOver.Hom R G), p.left.IsFiberwiseEquiv →
      ∃ g : (Over.post AlgSpace.ofScheme).obj F.over ⟶ M,
        Nonempty (Pseudofunctor.StrongTrans.Modification (p.left.vcomp π.left)
          (HodgeAtoms.Stack.ofPresheafHom g.left.hom)) ∧
        properDMStackBettiCycleClass hG proper π hc d a =
          homologyMap ℚ (2*d) (complexAlgebraicSpaceSchemeMap F.over g)
            (rationalFundamentalClass d F.over) := by
  intro R p hp
  obtain ⟨g,hg⟩ := HodgeAtoms.Stack.exists_algSpaceHom_of_stackHom π F.over p
  refine ⟨g,hg,?_⟩
  let W := (top_isClosedSubstack G.X).choose
  have hfull : IsIso (W.inclusionOver G).left :=
    ClosedSubstack.isIso_inclusionOver_left_of_forall G W (by
      intro T w
      rw [show W.objects.prop = _ from (top_isClosedSubstack G.X).choose_spec]
      trivial)
  have e : a = closedSubstackFundamentalChowClass G hG W d :=
    ha.unique ⟨W,hfull,(closedSubstackFundamentalCycle_existsUnique G hG W d).exists.choose_spec,rfl⟩
  have hR := schemeStackOver_dm_ft F.over
  have hpr := properDMStack_hom_isProper hR hG (schemeStackOver_isProper F.over) p
  have he := closedSubstackFundamentalChow_pushforward_iso hR hG p hpr hp (d : ℤ)
  rw [e.trans he.symm, properDMStackBettiCycleClass_pushforward hG proper π hc d F.over p g hg]
  rw [chowGroupSchemeStackHom_eq_chosen_toAddMonoidHom ℂ F.over.left (d : ℤ)]
  exact congrArg (homologyMap ℚ (2*d) (complexAlgebraicSpaceSchemeMap F.over g))
    (pointEvalFundamentalClass_eq_rationalFundamentalClass F d)

end HodgeAtoms
