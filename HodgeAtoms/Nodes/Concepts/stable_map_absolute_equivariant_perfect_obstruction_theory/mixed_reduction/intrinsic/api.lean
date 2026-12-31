module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.intrinsic
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.intrinsic
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.roof.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh.api
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- A marked atlas model induces a marking of the intrinsic relative complex. -/
theorem mixedMarkOfAtlas
    {k : Type} [Field k] {r : ℕ} {v dim : ℤ}
    {Q : StackOver (Spec (CommRingCat.of k))}
    (q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r)))) (Over.mk (𝟙 (Spec (CommRingCat.of k))))))
    (a : EdidinGrahamStablePair (K := k) r v dim)
    {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : StackOver S}
    (act : DmStackGroupAction (G := G) X.X X.toBase)
    (hX : IsDeligneMumford X.X) (hZ : IsDeligneMumford (a.mixed q).X)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    (ht : IsDeligneMumford (tripDom (G := G) X.toBase))
    {K : DerivedCategory (DifferentialStackModules X.X)}
    (desc : EquivariantActionGroupoidDescent S G hX act K hGX (smallEtaleHasDerivedCategory _)
      ht (smallEtaleHasDerivedCategory _))
    {E L : DerivedCategory (DifferentialStackModules (a.mixed q).X)}
    (i : E ≅ L) (hE : IsDmSmallQcoh hZ E)
    (p : StackInGroupoids.Hom (a.principalCover q).X X.X)
    (hP : IsDeligneMumford (a.principalCover q).X)
    (O : DmTorsorActionOverlap (a.principalProjection q).left p act)
    (htp : dmTorsorActionTriple (a.principalProjection q).left p act O)
    (jE : (dmStackDerivedPullback (a.principalProjection q).left hZ hP).obj E ≅
      (dmStackDerivedPullback p hX hP).obj K)
    (hj : DmEquivariantTorsorObjectMarking (a.principalProjection q).left p act O
      hX hP hZ hGX ht jE desc) :
    mixedResolvedByMark q a act hX hZ hGX ht desc L := by
  exact ⟨isDmSmallQcoh_of_retract hZ hE i.inv i.hom i.inv_hom_id, p, hP, O, htp, _,
    dmTorsorObjectMarking_precomp (X := X) _ p hP hZ O jE hj i.symm⟩

end HodgeAtoms
