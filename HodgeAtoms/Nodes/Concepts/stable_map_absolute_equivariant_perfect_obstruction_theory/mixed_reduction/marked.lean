module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_equivariant_torsor_object_marking
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom
import HodgeAtoms.Nodes.Concepts.descent_morphism_across_marked_overlap
public import HodgeAtoms.Nodes.Concepts.dm_kernel_pair_arrow_equation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
public import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.E

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {X : StackOver S}
/-- An equivariant map between the two marked objects satisfies descent on their common overlap. -/
theorem dmMarkedHomKernelPair {P Z : StackInGroupoids.{u}}
    {action : DmStackGroupAction (G := G) X.X X.toBase}
    {hX : IsDeligneMumford X.X}
    {hGX : IsDeligneMumford (groupSchemeActionProduct G X).X}
    {ht : IsDeligneMumford (tripDom (G := G) X.toBase)}
    (q : StackInGroupoids.Hom P Z) (p : StackInGroupoids.Hom P X.X)
    (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z) (O : DmTorsorActionOverlap q p action)
    {E K : DerivedCategory (DifferentialStackModules Z)}
    {U V : DerivedCategory (DifferentialStackModules X.X)}
    {dU : EquivariantActionGroupoidDescent S G hX action U hGX (smallEtaleHasDerivedCategory _)
      ht (smallEtaleHasDerivedCategory _)}
    {dV : EquivariantActionGroupoidDescent S G hX action V hGX (smallEtaleHasDerivedCategory _)
      ht (smallEtaleHasDerivedCategory _)}
    (jE : (dmStackDerivedPullback q hZ hP).obj E ≅ (dmStackDerivedPullback p hX hP).obj U)
    (jK : (dmStackDerivedPullback q hZ hP).obj K ≅ (dmStackDerivedPullback p hX hP).obj V)
    (eMarked : DmEquivariantTorsorObjectMarking q p action O hX hP hZ hGX ht jE dU)
    (kMarked : DmEquivariantTorsorObjectMarking q p action O hX hP hZ hGX ht jK dV)
    (f : U ⟶ V) (hf : IsEquivariantDerivedHom hX action dU dV f) :
    DmKernelPairArrowEquation q hP hZ
      (jE.hom ≫ (dmStackDerivedPullback p hX hP).map f ≫ jK.inv) := by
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
    f hf

end HodgeAtoms
