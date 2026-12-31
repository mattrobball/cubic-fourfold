module

public import Other.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme
public import HodgeAtoms.Nodes.def.chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.pushforward_eq_of_obj_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward_public.schemeStackOver_isProper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends

/-!
# The homology class of an evaluation cycle and self-maps of the target
-/

public section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicTopology.Singular HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped TensorProduct DirectSum

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

/-- Let `c` be a self-map of a projective scheme `P` over `ℂ` which preserves a proper morphism
`ev : M → P` on objects. Then pushforward along `c` preserves the homology class of the
pushforward along `ev` of every Chow class of `M`. -/
theorem homologyMap_evaluationCycle_of_self_map (P : Over S)
    [AlgebraicGeometry.IsIntegral P.left] [IsLocallyNoetherian P.left] [IsProjective P.hom]
    [hft : LocallyOfFiniteType (P.left ↘ S)] (c : P ⟶ P)
    (M : StackOver S)
    (hM : IsDeligneMumford M.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack M ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack M) :
    let PS : StackOver S := StackOver.mk (schemeStack P.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map P.hom))
    ∀ (hP : IsDeligneMumford PS.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack PS ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack PS)
      (ev : StackOver.Hom M PS) (proper : IsProperMorphismDMStacks hM hP ev)
      (_ : ∀ (U : Scheme.{0}) (x : M.X.toSchPseudofunctor.obj ⟨op U⟩),
        ((schemeStackMap c.left).app ⟨op U⟩).toFunctor.obj
          ((ev.left.app ⟨op U⟩).toFunctor.obj x) = (ev.left.app ⟨op U⟩).toFunctor.obj x)
      (t : ℕ) (a : rationalChowGroup M.X (t : ℤ)),
      let e := (exists_addEquiv_chowGroup_schemeStack ℂ P.left (t : ℤ)).choose
      let z : Homology ℚ (TopCat.of (ComplexPoint P)) (2 * t) := projectiveCycleClass P (t : ℤ)
        ((e.toIntLinearEquiv.toLinearMap.baseChange ℚ)
          (chowProperPushforward ℂ (t : ℤ) hM hP ev proper a))
      homologyMap ℚ (2 * t) (complexAnalytification.map c) z = z := by
  intro PS hP ev proper hev t a e z
  haveI : LocallyOfFiniteType P.hom := hft
  haveI : IsProper P.hom := inferInstance
  haveI : IsProper c.left := by
    haveI : IsProper (c.left ≫ P.hom) := by rw [Over.w c]; infer_instance
    exact IsProper.of_comp c.left P.hom
  let cS : StackOver.Hom PS PS := StackOver.Hom.mk' (schemeStackMap c.left) (fun U y => by
    change _ ≫ c.left ≫ P.hom = _ ≫ P.hom
    rw [Over.w c])
  have cproper : IsProperMorphismDMStacks hP hP cS :=
    properDMStack_hom_isProper hP hP (schemeStackOver_isProper P) cS
  let pushed := chowProperPushforward ℂ (t : ℤ) hM hP ev proper a
  have hpush : chowProperPushforward ℂ (t : ℤ) hP hP cS cproper pushed = pushed := by
    have h1 := congrArg (fun m => m a) (chowProperPushforward_comp ℂ (t : ℤ) hM hP hP ev cS
      proper cproper).2
    have h2 := congrArg (fun m => m a) (chowProperPushforward_eq_of_obj_eq (t : ℤ) hM hP
      (show M.toOver ⟶ PS.toOver from ev ≫ cS) ev
      (dmStackProperComposition hM hP hP ev cS proper cproper) proper hev)
    exact h1.symm.trans h2
  have hagree := schemeStack_chowProperPushforward ℂ P P c (t : ℤ) hP hP cS rfl cproper pushed
  have hagree' := hagree.symm.trans
    (congrArg (LinearMap.lTensor ℚ e.toAddMonoidHom.toIntLinearMap) hpush)
  refine (projectiveCycleClass_proper_pushforward P P c t _).symm.trans ?_
  exact congrArg (projectiveCycleClass P (t : ℤ)) hagree'

end HodgeAtoms
