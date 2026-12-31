module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.categorical_moduli_restriction
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.finite_inertia_restriction
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.uniform_of_categorical_of_finite_inertia
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.dm_separated_finite_self_isom

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u w

/-- The restriction of a coarse moduli map to a big fppf site over an arbitrary
scheme `S` (no separatedness on `S`) is a uniform categorical moduli space:
finite inertia over `S` by `dmSeparated_finiteSelfIsom` restricts by
`isFinite_inertiaProjection_toAlgebraicStack`, the coarse universal property
restricts by `isCategoricalModuliSpace_of_coarseModuliSpaceDMStack`, and
`isUniform_of_isCategorical_of_isFinite_inertia` upgrades categorical to uniform. -/
@[blueprint "def.stack_layer.stacks_bridge.uniform_moduli_restriction"]
theorem isUniformModuliSpace_of_coarseModuliSpaceDMStack {S : Scheme.{u}}
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS : B.Contains S) (X : StackOver S)
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hXalg : IsAlgebraicStack X.X)
    (hAX : ∃ (A : SmoothAtlas X.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (M : Over (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj S))
    (πM : EtalePresentation M.left.obj) (hπM : B.Contains πM.U)
    (p : StackOver.Hom X (StackOver.ofAlgSpace M))
    (hp : coarseModuliSpaceDMStack X hX.1 hX.2.1 hX.2.2 M.left p.left)
    (f : toCatFiberedInGroupoids B S hS X ⟶ Stacks.AlgebraicGeometry.Stack.fibredCategory B S hS
      (spaceRestriction B S hS M.left.obj M.hom.hom).toFunctor)
    (hf : ∀ a : ToBigFppfObj B S hS X,
      ∃ x : (spaceRestriction B S hS M.left.obj M.hom.hom).toFunctor.obj (op a.base),
        x.1 = pt M.left.obj ((p.left.app (.mk (op a.base.left.obj))).toFunctor.obj a.fiber) ∧
        f.hom.obj (toCatFiberedInGroupoidsObj B S hS a) = ⟨a.base, Discrete.mk x⟩) :
    ∃ f_lib : toAlgebraicStack.{u, w} B S hS X hXalg hAX ⟶
        Stacks.AlgebraicGeometry.Stack.algebraicSpaceStack.{u, w} B S hS
          (spaceRestriction B S hS M.left.obj M.hom.hom).toFunctor
          (isAlgebraicSpace_spaceRestriction B S hS M.left.obj M.left.property
            M.hom.hom πM hπM),
      HEq f_lib.hom f ∧
      Stacks.AlgebraicGeometry.Stack.IsUniformCategoricalModuliSpace B S hS
        ⟨(spaceRestriction B S hS M.left.obj M.hom.hom).toFunctor,
          isAlgebraicSpace_spaceRestriction B S hS M.left.obj M.left.property
            M.hom.hom πM hπM⟩ f := by
  have hcat := isCategoricalModuliSpace_of_coarseModuliSpaceDMStack B hS X hX hXalg hAX
    M πM hπM p hp f hf
  have hI : HasFiniteInertia X.X.toSchPseudofunctor :=
    fun E a R => dmSeparated_finiteSelfIsom X hX.1 hX.2.1 E a R
  have hfin := isFinite_inertiaProjection_toAlgebraicStack.{u, w} B hS X hXalg hAX hI
  rw [toAlgebraicStack_eq] at hfin
  let M_lib : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS :=
    ⟨(spaceRestriction B S hS M.left.obj M.hom.hom).toFunctor,
      isAlgebraicSpace_spaceRestriction B S hS M.left.obj M.left.property
        M.hom.hom πM hπM⟩
  let hasUniform (Y : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS) : Prop :=
    ∃ f_lib : Y ⟶ Stacks.AlgebraicGeometry.Stack.algebraicSpaceStack.{u, w} B S hS
        M_lib.obj M_lib.property,
      HEq f_lib.hom f ∧
      Stacks.AlgebraicGeometry.Stack.IsUniformCategoricalModuliSpace B S hS M_lib f
  suffices h : hasUniform (toAlgebraicStack.{u, w} B S hS X hXalg hAX) by
    exact h
  refine Eq.mpr (congrArg hasUniform (toAlgebraicStack_eq B S hS X hXalg hAX)) ?_
  exact ⟨Bicategory.InducedBicategory.mkHom f, HEq.rfl,
    isUniform_of_isCategorical_of_isFinite_inertia (Y := M_lib)
      (f := Bicategory.InducedBicategory.mkHom f) hfin hcat⟩

end HodgeAtoms.Stack.StacksBridge
