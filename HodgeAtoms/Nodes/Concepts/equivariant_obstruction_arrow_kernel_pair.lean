module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_equivariant_torsor_object_marking
import HodgeAtoms.Nodes.Concepts.descent_morphism_across_marked_overlap
public import HodgeAtoms.Nodes.Concepts.dm_kernel_pair_arrow_equation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
public import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.E

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {X Y : StackOver S}
variable {f : StackInGroupoids.Hom X.X Y.X}
variable {action : DmStackGroupAction (G := G) X.X X.toBase}
variable {actY : DmStackGroupAction (G := G) Y.X Y.toBase}
variable {m : EquivariantDmStackMorphism X.X Y.X X.toBase Y.toBase f action actY}
variable {hX : IsDeligneMumford X.X} {hY : IsAlgebraicStack Y.X}
variable {hGX : IsDeligneMumford (groupSchemeActionProduct G X).X}
variable {hGY : IsAlgebraicStack (groupSchemeActionProduct G Y).X} {hFlat : Flat G.hom}
variable (pot : EquivariantPerfectObstructionTheory m hX hY hGX hGY hFlat)
variable (B : RelativeDmCotangentPresentation m.onProduct)

/-- For a morphism `q : P → Z` of Deligne–Mumford stacks, downstairs derived
objects `E` and `K` on `Z`, pullback identifications `jE` and `jK` with the
presenting complex and the cotangent object of `pot`, and a geometric overlap
comparison `O` (its transition map to the action product and its two face
2-cells) marking both identifications, equivariance of the actual obstruction
morphism implies the kernel-pair equation for its transport along `q`. No
cover or torsor property of `q` is assumed. -/
@[blueprint "equivariant_obstruction_arrow_kernel_pair"]
theorem equivariantObstructionArrowKernelPair {P Z : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom P Z) (p : StackInGroupoids.Hom P X.X)
    (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z) (O : DmTorsorActionOverlap q p action)
    {E K : DerivedCategory (DifferentialStackModules Z)}
    (jE : (dmStackDerivedPullback q hZ hP).obj E ≅ (dmStackDerivedPullback p hX hP).obj pot.E)
    (jK : (dmStackDerivedPullback q hZ hP).obj K ≅ (dmStackDerivedPullback p hX hP).obj
      (pot.underlying.presentation.cotangentObject hX hY))
    (eMarked : DmEquivariantTorsorObjectMarking q p action O hX hP hZ hGX
      pot.linearization.hTriple jE pot.sourceDescent)
    (kMarked : DmEquivariantTorsorObjectMarking q p action O hX hP hZ hGX
      pot.linearization.hTriple jK
      (dmCotangentActionDescent m hX hY hGX hGY pot.underlying.presentation B hFlat
        pot.linearization.hTriple)) :
    DmKernelPairArrowEquation q hP hZ
      (jE.hom ≫ (dmStackDerivedPullback p hX hP).map pot.underlying.morphism ≫ jK.inv) := by
  let R := twoFibreProductStack q q
  let hR : IsDeligneMumford R := dmStackFibreProduct_isDeligneMumford q q hP hZ hP
  let a : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q q
  let b : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q q
  let product := (groupSchemeActionProduct G X).X
  let s : StackInGroupoids.Hom product X.X := groupSchemeActionProjectionPseudofunctor G X
  let θ := dmDerivedPullbackSquareOfTwoCell (W := R) (U := P) (V := P) (X := Z)
    q a q b (twoFibreProductComm.{u, u + 1} q q) hZ hP hP hR
  let ca := dmDerivedPullbackSquareOfTwoCell (W := R) (U := P) (V := product) (X := X.X)
    p a s O.transition O.before hX hP hGX hR
  let cb := dmDerivedPullbackSquareOfTwoCell (W := R) (U := P) (V := product) (X := X.X)
    p b action.smul O.transition O.afterAction hX hP hGX hR
  exact descentMorphismAcrossMarkedOverlap (dmStackDerivedPullback q hZ hP)
    (dmStackDerivedPullback p hX hP) (dmStackDerivedPullback a hP hR) (dmStackDerivedPullback b hP hR)
    (dmStackDerivedPullback s hX hGX) (dmStackDerivedPullback action.smul hX hGX)
    (dmStackDerivedPullback O.transition hGX hR) θ ca cb jE jK _ _ eMarked kMarked
    pot.underlying.morphism (pot.equivariant B)

end HodgeAtoms
