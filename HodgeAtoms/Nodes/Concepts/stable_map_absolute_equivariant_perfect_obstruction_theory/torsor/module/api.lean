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

public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_etale.api
import all HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

unseal dmModulePullback in
/-- The specified square of stacks induces a square of module pullbacks. -/
def dmModuleSquareOfCell {W U V X : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom U X) (a : StackInGroupoids.Hom W U)
    (p : StackInGroupoids.Hom V X) (b : StackInGroupoids.Hom W V)
    (c : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := W.toSchPseudofunctor)
      (G := X.toSchPseudofunctor)) (a.vcomp q) (b.vcomp p))
    (hX : IsDeligneMumford X) (hU : IsDeligneMumford U)
    (hV : IsDeligneMumford V) (hW : IsDeligneMumford W) :
    dmModulePullback q hX hU ⋙ dmModulePullback a hU hW ≅
      dmModulePullback p hX hV ⋙ dmModulePullback b hV hW :=
  dmModulePullbackComp a q hW hU hX ≪≫
    Sheaf.modulePullbackTwoIso.{u+1} (etaleRingedToposTwoCellIso hX hW c) ≪≫
    (dmModulePullbackComp b p hW hV hX).symm

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {X : StackOver S}
variable {P Z : StackInGroupoids.{u}} (q : StackInGroupoids.Hom P Z)
variable (p : StackInGroupoids.Hom P X.X) (action : DmStackGroupAction (G := G) X.X X.toBase)
variable (O : DmTorsorActionOverlap q p action)
variable (hX : IsDeligneMumford X.X) (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
variable (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)

/-- A bundle identification on the cover intertwines its canonical
kernel-pair identification with the prescribed group action. -/
def DmTorsorModuleMarking
    {E : DifferentialStackModules Z}
    {A : DifferentialStackModules X.X}
    (j : (dmModulePullback q hZ hP).obj E ⟶ (dmModulePullback p hX hP).obj A)
    (l : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G X) hX hGX).obj A ≅
      (dmModulePullback action.smul hX hGX).obj A) : Prop :=
  let R := twoFibreProductStack q q
  let hR : IsDeligneMumford R := private_decl% (dmStackFibreProduct_isDeligneMumford q q hP hZ hP)
  let a : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q q
  let b : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q q
  let product := (groupSchemeActionProduct G X).X
  let s : StackInGroupoids.Hom product X.X := groupSchemeActionProjectionPseudofunctor G X
  let θ := dmModuleSquareOfCell (W := R) (U := P) (V := P) (X := Z)
    q a q b (twoFibreProductComm.{u, u + 1} q q) hZ hP hP hR
  let ca := dmModuleSquareOfCell (W := R) (U := P) (V := product) (X := X.X)
    p a s O.transition O.before hX hP hGX hR
  let cb := dmModuleSquareOfCell (W := R) (U := P) (V := product) (X := X.X)
    p b action.smul O.transition O.afterAction hX hP hGX hR
  CommSq ((dmModulePullback a hP hR).map j ≫ ca.hom.app A) (θ.hom.app E)
    ((dmModulePullback O.transition hGX hR).map l.hom)
    ((dmModulePullback b hP hR).map j ≫ cb.hom.app A)

end HodgeAtoms
