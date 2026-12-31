module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_projection
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.module.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.triple
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.presented.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare.api

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.compatible.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.effective
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The linearized differential descends to an arrow of vector bundles with both kernel pair markings. -/
theorem goodPairLinearizedDifferential
    {k : Type} [Field k] {r : ℕ} {v dim : ℤ}
    {Q : StackOver (Spec (CommRingCat.of k))}
    (q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r)))) (Over.mk (𝟙 (Spec (CommRingCat.of k))))))
    (a : EdidinGrahamStablePair (K := k) r v dim)
    {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : StackOver S}
    (p : StackInGroupoids.Hom (a.principalCover q).X X.X)
    (act : DmStackGroupAction (G := G) X.X X.toBase)
    (O : DmTorsorActionOverlap (a.principalProjection q).left p act)
    (hX : IsDeligneMumford X.X) (hP : IsDeligneMumford (a.principalCover q).X)
    (hZ : IsDeligneMumford (a.mixed q).X)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    (hO : dmTorsorActionTriple (a.principalProjection q).left p act O)
    (K : DerivedCategory (DifferentialStackModules X.X))
    (A : GlobalTwoTermPresentation X.X hX K)
    (lin : EquivariantTwoTermLinearization S G hX act K A hGX) :
    let Z := (a.mixed q).X
    let c := (a.principalProjection q).left
    ∃ d : Arrow (DifferentialStackModules Z),
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) d.left ∧
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) d.right ∧
      ∃ e : (dmModulePullback c hZ hP).mapArrow.obj d ≅
          (dmModulePullback p hX hP).mapArrow.obj (Arrow.mk A.differential),
        DmTorsorModuleMarking c p act O hX hP hZ hGX e.hom.left lin.linNeg.lin ∧
        DmTorsorModuleMarking c p act O hX hP hZ hGX e.hom.right lin.linZero.lin := by
  exact linearizedDifferentialOfEffective (a.principalProjection q).left p act O hX hP hZ hGX
    hO K A lin (goodPairEffectiveBundle q a hP hZ)

end HodgeAtoms
