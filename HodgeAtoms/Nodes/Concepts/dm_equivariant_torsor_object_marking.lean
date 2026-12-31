module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_torsor_action_overlap
public import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_square_of_two_cell
public import Mathlib.CategoryTheory.CommSq
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.EquivariantActionGroupoidDescent
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.tripDom

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {X : StackOver S}
variable {P Z : StackInGroupoids.{u}} (q : StackInGroupoids.Hom P Z)
variable (p : StackInGroupoids.Hom P X.X) (action : DmStackGroupAction (G := G) X.X X.toBase)
variable (O : DmTorsorActionOverlap q p action)
variable (hX : IsDeligneMumford X.X) (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
variable (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
variable (hTriple : IsDeligneMumford (tripDom (G := G) X.toBase))

/-- The geometric marking of a single descended object on the actual kernel
pair, by a specified action-groupoid descent datum (group linearization) on the
object on `X`. The two face identifications use the cells of the action
comparison, and the square uses the underlying isomorphism of the datum. -/
@[blueprint "dm_equivariant_torsor_object_marking"]
def DmEquivariantTorsorObjectMarking
    {E : DerivedCategory (DifferentialStackModules Z)}
    {A : DerivedCategory (DifferentialStackModules X.X)}
    (j : (dmStackDerivedPullback q hZ hP).obj E ≅ (dmStackDerivedPullback p hX hP).obj A)
    (α : EquivariantActionGroupoidDescent S G hX action A hGX
      (smallEtaleHasDerivedCategory _) hTriple (smallEtaleHasDerivedCategory _)) : Prop :=
  let R := twoFibreProductStack q q
  let hR : IsDeligneMumford R := private_decl% (dmStackFibreProduct_isDeligneMumford q q hP hZ hP)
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
  CommSq (((dmStackDerivedPullback a hP hR).mapIso j) ≪≫ ca.app A).hom (θ.hom.app E)
    ((dmStackDerivedPullback O.transition hGX hR).map α.descentIso.hom)
    (((dmStackDerivedPullback b hP hR).mapIso j) ≪≫ cb.app A).hom

end HodgeAtoms
