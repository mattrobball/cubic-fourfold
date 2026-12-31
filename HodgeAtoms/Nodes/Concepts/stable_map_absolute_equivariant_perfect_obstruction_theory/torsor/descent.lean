module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_projection
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.module.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.triple
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.presented.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.differential
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.lift

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- A linearized two-term presentation descends to a marked two-term complex on each mixed stage. -/
theorem goodPairTwoTermDescent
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
    (lin : EquivariantTwoTermLinearization S G hX act K A hGX)
    (desc : EquivariantActionGroupoidDescent S G hX act K hGX (smallEtaleHasDerivedCategory _)
      lin.hTriple (smallEtaleHasDerivedCategory _))
    (hs : lin.PresentationSquare S G hX (smallEtaleHasDerivedCategory _) desc) :
    let Z := (a.mixed q).X
    let c := (a.principalProjection q).left
    ∃ R : CochainComplex (DifferentialStackModules Z) ℤ,
    R.IsStrictlyGE (-1) ∧ R.IsStrictlyLE 0 ∧
    SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) (R.X (-1)) ∧
    SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) (R.X 0) ∧
    let B := HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) A.differential (by decide)
    ∃ j : (dmStackDerivedPullback c hZ hP).obj (DerivedCategory.Q.obj R) ≅
        (dmStackDerivedPullback p hX hP).obj (DerivedCategory.Q.obj B),
      Sheaf.IsPresentedPullbackIso (inducedEtaleRingedToposMorphism c hZ hP)
        (inducedEtaleRingedToposMorphism p hX hP) R B j ∧
      DmEquivariantTorsorObjectMarking c p act O hX hP hZ hGX lin.hTriple
        (j ≪≫ (dmStackDerivedPullback p hX hP).mapIso A.iso) desc := by
  intro Z c
  obtain ⟨d, hl, hr, e, hn, hz⟩ := goodPairLinearizedDifferential q a p act O hX hP hZ hGX hO K A lin
  refine ⟨HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) d.hom (by decide),
    ?_, ?_, ?_, ?_, torsorMarking_of_arrowSquare c p act O hX hP hZ hGX K A lin desc hs d hl hr e hn hz⟩
  · rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    apply HomologicalComplex.isZero_double_X <;> omega
  · rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    apply HomologicalComplex.isZero_double_X <;> omega
  · simpa [HomologicalComplex.double] using hl
  · simpa [HomologicalComplex.double] using hr

end HodgeAtoms
