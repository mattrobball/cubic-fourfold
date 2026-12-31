module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_equivariant_torsor_object_marking
public import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso
import HodgeAtoms.Nodes.Concepts.fixed_obstruction_descent_iso.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.change_projection
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.marking_restriction
public section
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
/-- The kernel pair description of a marking for the original projection. -/
theorem torsorMarking_iff_fixed
    (hR : IsDeligneMumford (twoFibreProductStack q q))
    {E : DerivedCategory (DifferentialStackModules Z)}
    {A : DerivedCategory (DifferentialStackModules X.X)}
    (j : (dmStackDerivedPullback q hZ hP).obj E ≅ (dmStackDerivedPullback p hX hP).obj A)
    (α : EquivariantActionGroupoidDescent S G hX action A hGX
      (smallEtaleHasDerivedCategory _) hTriple (smallEtaleHasDerivedCategory _)) :
  let R := twoFibreProductStack q q
  let a : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q q
  let b : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q q
  let product := (groupSchemeActionProduct G X).X
  let s : StackInGroupoids.Hom product X.X := groupSchemeActionProjectionPseudofunctor G X
  let θ := dmDerivedPullbackSquareOfTwoCell (W := R) (U := P) (V := P) (X := Z)
    q a q b (twoFibreProductComm.{u, u + 1} q q) hZ hP hP hR
  DmEquivariantTorsorObjectMarking q p action O hX hP hZ hGX hTriple j α ↔
    ((dmStackDerivedPullback a hP hR).mapIso j).symm ≪≫ θ.app E ≪≫
      (dmStackDerivedPullback b hP hR).mapIso j =
    fixedObstructionDescentIso p O.transition s action.smul a b
      O.before
      O.afterAction
      hX hP hGX hR A α.descentIso := by
  intro R a b product s θ
  rw [fixedObstructionDescentIso_def]
  unfold DmEquivariantTorsorObjectMarking
  refine marking_square_cancel
    ((dmStackDerivedPullback a hP hR).mapIso j) ((dmStackDerivedPullback b hP hR).mapIso j)
    _ _ ((dmDerivedPullbackSquareOfTwoCell p a s O.transition O.before hX hP hGX hR).app A)
    ((dmDerivedPullbackSquareOfTwoCell p b action.smul O.transition O.afterAction hX hP hGX hR).app A)
    _ _ (θ.app E) ((dmStackDerivedPullback O.transition hGX hR).mapIso α.descentIso) rfl rfl
end HodgeAtoms
