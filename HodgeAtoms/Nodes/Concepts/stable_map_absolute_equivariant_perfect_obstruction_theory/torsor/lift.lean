module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_projection
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.module.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.triple
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.presented.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.lift.assembly

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Two compatible module markings of a differential induce the specified derived action marking. -/
theorem torsorMarking_of_arrowSquare
    {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : StackOver S}
    {P Z : StackInGroupoids.{0}} (c : StackInGroupoids.Hom P Z)
    (p : StackInGroupoids.Hom P X.X)
    (act : DmStackGroupAction (G := G) X.X X.toBase)
    (O : DmTorsorActionOverlap c p act)
    (hX : IsDeligneMumford X.X) (hP : IsDeligneMumford P)
    (hZ : IsDeligneMumford Z) (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    (K : DerivedCategory (DifferentialStackModules X.X))
    (A : GlobalTwoTermPresentation X.X hX K)
    (lin : EquivariantTwoTermLinearization S G hX act K A hGX)
    (desc : EquivariantActionGroupoidDescent S G hX act K hGX (smallEtaleHasDerivedCategory _)
      lin.hTriple (smallEtaleHasDerivedCategory _))
    (hs : lin.PresentationSquare S G hX (smallEtaleHasDerivedCategory _) desc)
    (d : Arrow (DifferentialStackModules Z))
    (hl : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) d.left)
    (hr : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) d.right)
    (e : (dmModulePullback c hZ hP).mapArrow.obj d ≅
      (dmModulePullback p hX hP).mapArrow.obj (Arrow.mk A.differential))
    (hn : DmTorsorModuleMarking c p act O hX hP hZ hGX e.hom.left lin.linNeg.lin)
    (hz : DmTorsorModuleMarking c p act O hX hP hZ hGX e.hom.right lin.linZero.lin) :
    let R := HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) d.hom (by decide)
    let B := HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) A.differential (by decide)
    ∃ j : (dmStackDerivedPullback c hZ hP).obj (DerivedCategory.Q.obj R) ≅
        (dmStackDerivedPullback p hX hP).obj (DerivedCategory.Q.obj B),
      Sheaf.IsPresentedPullbackIso (inducedEtaleRingedToposMorphism c hZ hP)
        (inducedEtaleRingedToposMorphism p hX hP) R B j ∧
      DmEquivariantTorsorObjectMarking c p act O hX hP hZ hGX lin.hTriple
        (j ≪≫ (dmStackDerivedPullback p hX hP).mapIso A.iso) desc := by
  obtain ⟨j, hj, -, hm⟩ := torsorMarking_of_arrowSquare_comparison c p act O hX hP hZ hGX K A lin desc
    hs d e hn hz hl hr
  exact ⟨j, hj, hm⟩

end HodgeAtoms
