module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.differential

import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.bridge
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.underlyingInclusion.by_underlying.api

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

set_option quotPrecheck false in
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

seal DerivedCategory.Q

/-- A condition expressed by equality in degree zero can be replaced inside any predicate
by equality with the module morphism inducing the given derived arrow. -/
theorem singleMapPredicate {X : StackInGroupoids.{u}} {M N : DifferentialStackModules X}
    (P : ((M ⟶ N) → Prop) → Prop) (g : M ⟶ N) (φ : dmDegreeZero M ⟶ dmDegreeZero N)
    (hg : DerivedCategory.Q.map ((CochainComplex.singleFunctor (DifferentialStackModules X) 0).map g) = φ)
    (h : P (fun f => DerivedCategory.Q.map
      ((CochainComplex.singleFunctor (DifferentialStackModules X) 0).map f) = φ)) :
    P (fun f => f = g) := by
  subst φ
  have he : (fun f : M ⟶ N => DerivedCategory.Q.map
      ((CochainComplex.singleFunctor (DifferentialStackModules X) 0).map f) =
      DerivedCategory.Q.map ((CochainComplex.singleFunctor (DifferentialStackModules X) 0).map g)) =
      (fun f => f = g) := by
    funext f
    exact propext ⟨single_map_injective, by rintro rfl; rfl⟩
  exact (congrArg P he).mp h

attribute [local instance high] TauCeti.Ring.IsNagata.toIsNoetherian
attribute [local implicit_reducible] StackOver.toOver EquivariantDMStack.restrictGroup
set_option backward.isDefEq.respectTransparency true

/-- A property of the inclusion and the condition specifying a module map by its derived
image holds for any preimage of that arrow after transporting to the underlying action map. -/
theorem movingDifferentialPredicate_base {k : Type u} [Field k] {D : TorusObstructionFixedData k}
    (R : MovingBundleResolution D)
    (P : ∀ i : StackOver.Hom (OnBase D.inclusion.stack) (OnBase D.space.stack),
      ((R.moving.bundles.complex.X 0 ⟶ (dmModulePullback i.left D.space.isDM.1
        D.inclusion.isDM.1).obj (dmBaseDifferentials D.space.isDM.1 D.space.toStackOver.toBase)) →
        Prop) → Prop)
    (h : P D.underlyingInclusion (fun f =>
      DerivedCategory.Q.map ((CochainComplex.singleFunctor
        (DifferentialStackModules (OnBase D.inclusion.stack).X) 0).map f) =
          R.moving.degreeZeroToComplex ≫ D.restrictedToDifferentials)) :
    let Z := (OnBase D.inclusion.stack).X
    let I := StackOver.Hom (OnBase D.inclusion.stack) (OnBase D.space.stack)
    let N : I → DifferentialStackModules Z := fun i =>
      (dmModulePullback i.left D.space.isDM.1 D.inclusion.isDM.1).obj
        (dmBaseDifferentials D.space.isDM.1 D.space.toStackOver.toBase)
    let M : DifferentialStackModules Z := R.moving.bundles.complex.X 0
    let cond := fun (i : I) (φ : D.restrictedComplex ⟶ dmDegreeZero (N i)) =>
      ∀ (g : M ⟶ N i), DerivedCategory.Q.map ((CochainComplex.singleFunctor
        (DifferentialStackModules Z) 0).map g) = R.moving.degreeZeroToComplex ≫ φ →
        P i (fun f => f = g)
    cond (coherentActionUnderlyingMap (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))
        D.inclusion.stack (trivialCoherentAction _ D.inclusion.stack.val) D.space.stack
        (D.space.action.restrictGroup (yonedaGrp.map D.isogeny)) D.inclusion.equivariant)
      D.restrictedToDifferentialsByUnderlying := by
  intro Z I N M cond
  refine D.restrictedToDifferentialsByUnderlying_of cond ?_
  intro g hg
  with_reducible_and_instances
    exact singleMapPredicate (X := Z) (M := M) (N := N D.underlyingInclusion)
      (P D.underlyingInclusion) g _ hg h

end HodgeAtoms
