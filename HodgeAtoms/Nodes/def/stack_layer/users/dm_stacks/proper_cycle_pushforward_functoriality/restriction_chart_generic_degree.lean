module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_map
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.ProperPushforwardCyclesInDimension
public import StacksFrontier.AlgebraicGeometry.Spaces.OpenChartResidueFieldSquare
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_algebraic_stack_ess_surj
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_map.api
import StacksFrontier.AlgebraicGeometry.Spaces.PointsOpenEmbedding
import StacksFrontier.AlgebraicGeometry.Spaces.Chow.VanishingLocusTopCycle
import StacksFrontier.AlgebraicGeometry.Spaces.Chow.ProperPushforwardClosedImmersionSquare
import StacksFrontier.AlgebraicGeometry.Spaces.Chow.ProperPushforwardPrincipalDivisor
import StacksFrontier.AlgebraicGeometry.Morphisms.DimensionFormula.FunctionField

/-!
# Generic point and degree of a restricted map read on scheme charts

Top-arrow step of
`def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.space_coarse_degree_one`:
for a morphism `t : F ⟶ G` of presheaves over the base of a dimension situation `D` whose
restrictions to the big fppf site of `D` are good, with integral closed subspaces `ZF`, `ZG`
equal to the whole restrictions, and integral scheme charts `jA : h_A ⟶ F`, `jB : h_B ⟶ G` of
the site that are representable open immersions, with a dominant `g : A ⟶ B` making the chart
square commute, the restriction of `t` sends the ambient generic point of `ZF` to that of `ZG`,
and the degree of `ZF` over its image along the restriction of `t` is the residue degree of `g`
at the generic point of `A`. No stacks or weights are involved.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

attribute [local instance] Stacks.AlgebraicGeometry.Space.pointTopology

/-- The restriction of `t` sends the ambient generic point of the whole source to that of the
whole target, and its degree over the image is the residue degree at the generic point of a
compatible dominant map of integral open charts: see the file docstring. -/
@[blueprint "def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.space_coarse_degree_one.restriction_chart_generic_degree"]
theorem restrictionChartGenericDegree
    {D : Stacks.AlgebraicGeometry.Space.BaseSpaceDimensionSituation.{u}}
    {F G : SchemePresheaf.{u}} {qF : F ⟶ yoneda.obj D.base} {qG : G ⟶ yoneda.obj D.base}
    (t : F ⟶ G) (ht : t ≫ qG = qF)
    (sF : (StacksBridge.spaceRestriction D.site D.base D.base_mem F qF).toFunctor ⟶ D.space)
    (sG : (StacksBridge.spaceRestriction D.site D.base D.base_mem G qG).toFunctor ⟶ D.space)
    (hF : D.IsGood sF) (hG : D.IsGood sG)
    (ZF : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace D.site D.base D.base_mem
      (StacksBridge.spaceRestriction D.site D.base D.base_mem F qF).toFunctor)
    (ZG : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace D.site D.base D.base_mem
      (StacksBridge.spaceRestriction D.site D.base D.base_mem G qG).toFunctor)
    (hZF : ZF.subspace = ⊤) (hZG : ZG.subspace = ⊤)
    {A B : Scheme.{u}} [AlgebraicGeometry.IsIntegral A] [AlgebraicGeometry.IsIntegral B]
    (hA : D.site.Contains A) (hB : D.site.Contains B)
    (jA : yoneda.obj A ⟶ F) (jB : yoneda.obj B ⟶ G)
    (hjA : (@IsOpenImmersion).presheaf jA) (hjB : (@IsOpenImmersion).presheaf jB)
    (g : A ⟶ B) [IsDominant g] (hg : yoneda.map g ≫ jB = jA ≫ t) :
    Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem _
        (StacksBridge.spaceRestrictionMap t ht) (ZF.ambientGenericPoint D.site D.base D.base_mem) =
      ZG.ambientGenericPoint D.site D.base D.base_mem ∧
    Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.degreeOverImage D sF sG hF hG
        (StacksBridge.spaceRestrictionMap t ht) ZF = g.residueDegree (genericPoint A) := by
  set CA : Stacks.AlgebraicGeometry.BigFppfOver D.site D.base D.base_mem :=
    Stacks.AlgebraicGeometry.siteObject D.site D.base D.base_mem hA (yoneda.preimage (jA ≫ qF)) with hCA
  set CB : Stacks.AlgebraicGeometry.BigFppfOver D.site D.base D.base_mem :=
    Stacks.AlgebraicGeometry.siteObject D.site D.base D.base_mem hB (yoneda.preimage (jB ≫ qG)) with hCB
  -- Scheme charts of the two restrictions.
  obtain ⟨cA, hcA, hsecA⟩ := StacksBridge.exists_openChart_spaceRestriction
    D.site D.base D.base_mem qF hA jA hjA
  obtain ⟨cB, hcB, hsecB⟩ := StacksBridge.exists_openChart_spaceRestriction
    D.site D.base D.base_mem qG hB jB hjB
  -- Lift `g` to a morphism of site objects over the base.
  have hw : g ≫ yoneda.preimage (jB ≫ qG) =
      D.site.inclusion.map CA.hom := by
    show g ≫ yoneda.preimage (jB ≫ qG) = yoneda.preimage (jA ≫ qF)
    apply CategoryTheory.yoneda.map_injective
    simp only [yoneda.map_comp, yoneda.map_preimage]
    rw [← CategoryTheory.Category.assoc, hg, CategoryTheory.Category.assoc, ht]
  obtain ⟨hlift, hmap_h⟩ : ∃ h : CA ⟶ CB,
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme D.site D.base D.base_mem).map h = g :=
    ⟨Stacks.AlgebraicGeometry.BigFppfOver.homMk D.site D.base D.base_mem hB (yoneda.preimage (jB ≫ qG)) g hw,
      Stacks.AlgebraicGeometry.BigFppfOver.toScheme_map_homMk (T := CA) D.site D.base D.base_mem hB
        (yoneda.preimage (jB ≫ qG)) g hw⟩
  -- The chart square commutes.
  have hcomm : yoneda.map hlift ≫ cB =
      cA ≫ StacksBridge.spaceRestrictionMap t ht := by
    ext X x
    apply Subtype.ext
    have hgapp : jB.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme D.site D.base D.base_mem).obj X.unop))
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme D.site D.base D.base_mem).map x ≫ g) =
        t.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme D.site D.base D.base_mem).obj X.unop))
          (jA.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme D.site D.base D.base_mem).obj X.unop))
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme D.site D.base D.base_mem).map x)) := by
      have h := congrFun (congrArg (fun α => α.app
        (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme D.site D.base D.base_mem).obj X.unop))) hg)
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme D.site D.base D.base_mem).map x)
      simpa using h
    show (cB.app X (x ≫ hlift)).1 =
      ((StacksBridge.spaceRestrictionMap t ht).app X (cA.app X x)).1
    rw [hsecB X (x ≫ hlift), StacksBridge.spaceRestrictionMap_app, hsecA X x,
      Functor.map_comp, hmap_h]
    exact hgapp
  -- Generic points of the charts, as points of the represented presheaves.
  set aA : Stacks.AlgebraicGeometry.Space.points D.site D.base D.base_mem (yoneda.obj CA) :=
    (Stacks.AlgebraicGeometry.Space.schemePointRepresentative D.site D.base D.base_mem CA
      (genericPoint A)).class D.site D.base D.base_mem (yoneda.obj CA) with haA
  set aB : Stacks.AlgebraicGeometry.Space.points D.site D.base D.base_mem (yoneda.obj CB) :=
    (Stacks.AlgebraicGeometry.Space.schemePointRepresentative D.site D.base D.base_mem CB
      (genericPoint B)).class D.site D.base D.base_mem (yoneda.obj CB) with haB
  have haA_eq : aA = (Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph D.site D.base D.base_mem CA).symm
      (genericPoint A) := by
    have hpt : Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph D.site D.base D.base_mem CA aA =
        genericPoint A := by
      rw [haA, Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph_apply, Stacks.AlgebraicGeometry.Space.pointsToScheme_class,
        Stacks.AlgebraicGeometry.Space.schemePointRepresentative_point]
    rw [← hpt]
    exact (Homeomorph.symm_apply_apply _ _).symm
  have haB_eq : aB = (Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph D.site D.base D.base_mem CB).symm
      (genericPoint B) := by
    have hpt : Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph D.site D.base D.base_mem CB aB =
        genericPoint B := by
      rw [haB, Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph_apply, Stacks.AlgebraicGeometry.Space.pointsToScheme_class,
        Stacks.AlgebraicGeometry.Space.schemePointRepresentative_point]
    rw [← hpt]
    exact (Homeomorph.symm_apply_apply _ _).symm
  have haA_gen : IsGenericPoint aA Set.univ := by
    rw [haA_eq, isGenericPoint_def, ← Set.image_singleton,
      ← Homeomorph.image_closure (Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph D.site D.base
        D.base_mem CA).symm {genericPoint A}]
    exact (congrArg _ (genericPoint_closure A)).trans
      (Set.image_univ_of_surjective
        (Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph D.site D.base D.base_mem CA).symm.surjective)
  have haB_gen : IsGenericPoint aB Set.univ := by
    rw [haB_eq, isGenericPoint_def, ← Set.image_singleton,
      ← Homeomorph.image_closure (Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph D.site D.base
        D.base_mem CB).symm {genericPoint B}]
    exact (congrArg _ (genericPoint_closure B)).trans
      (Set.image_univ_of_surjective
        (Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph D.site D.base D.base_mem CB).symm.surjective)
  have hbF_gen : IsGenericPoint (ZF.ambientGenericPoint D.site D.base D.base_mem)
      Set.univ := by
    have h := Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.isGenericPoint_ambientGenericPoint
      D.site D.base D.base_mem hF.1 ZF
    rwa [hZF, Stacks.AlgebraicGeometry.Space.subspacePointSet_top] at h
  have hbG_gen : IsGenericPoint (ZG.ambientGenericPoint D.site D.base D.base_mem)
      Set.univ := by
    have h := Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.isGenericPoint_ambientGenericPoint
      D.site D.base D.base_mem hG.1 ZG
    rwa [hZG, Stacks.AlgebraicGeometry.Space.subspacePointSet_top] at h
  haveI : T0Space (Stacks.AlgebraicGeometry.Space.points D.site D.base D.base_mem
      (StacksBridge.spaceRestriction D.site D.base D.base_mem F qF).toFunctor) :=
    Stacks.AlgebraicGeometry.Space.t0Space_points_of_isDecentSpace D.site D.base D.base_mem hF.1
      (D.isDecentSpace_of_isGood sF hF)
  haveI : T0Space (Stacks.AlgebraicGeometry.Space.points D.site D.base D.base_mem
      (StacksBridge.spaceRestriction D.site D.base D.base_mem G qG).toFunctor) :=
    Stacks.AlgebraicGeometry.Space.t0Space_points_of_isDecentSpace D.site D.base D.base_mem hG.1
      (D.isDecentSpace_of_isGood sG hG)
  haveI : PreirreducibleSpace (Stacks.AlgebraicGeometry.Space.points D.site D.base D.base_mem
      (StacksBridge.spaceRestriction D.site D.base D.base_mem F qF).toFunctor) :=
    (preirreducibleSpace_iff _).2 hbF_gen.isIrreducible.isPreirreducible
  haveI : PreirreducibleSpace (Stacks.AlgebraicGeometry.Space.points D.site D.base D.base_mem
      (StacksBridge.spaceRestriction D.site D.base D.base_mem G qG).toFunctor) :=
    (preirreducibleSpace_iff _).2 hbG_gen.isIrreducible.isPreirreducible
  have hZF_eq : ZF.ambientGenericPoint D.site D.base D.base_mem =
      Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem (yoneda.obj CA) cA aA := by
    have h := Stacks.IsGenericPoint.map_eq_of_isOpenEmbedding
      (Stacks.AlgebraicGeometry.Space.isOpenEmbedding_pointsMap D.site D.base D.base_mem cA hcA) haA_gen hbF_gen
    exact h.symm
  have hZG_eq : ZG.ambientGenericPoint D.site D.base D.base_mem =
      Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem (yoneda.obj CB) cB aB := by
    have h := Stacks.IsGenericPoint.map_eq_of_isOpenEmbedding
      (Stacks.AlgebraicGeometry.Space.isOpenEmbedding_pointsMap D.site D.base D.base_mem cB hcB) haB_gen hbG_gen
    exact h.symm
  refine ⟨?_, ?_⟩
  · rw [hZF_eq, hZG_eq,
      ← Stacks.AlgebraicGeometry.Space.pointsMap_comp_apply D.site D.base D.base_mem cA
        (StacksBridge.spaceRestrictionMap t ht) aA,
      ← hcomm,
      Stacks.AlgebraicGeometry.Space.pointsMap_comp_apply D.site D.base D.base_mem (yoneda.map hlift) cB aA]
    congr 1
    have hggen : g (genericPoint A) = genericPoint B :=
      Stacks.AlgebraicGeometry.genericPoint_eq_of_isDominant g
    rw [haA, Stacks.AlgebraicGeometry.Space.pointsMap_yoneda_map_schemePointRepresentative_class, hmap_h,
      hggen, ← haB]
  · rw [Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.degreeOverImage_eq_functionFieldDegree,
      Stacks.AlgebraicGeometry.Space.functionFieldDegree_eq_finrank_of_ambientGenericPoint_eq D sF hF sG hG
        (StacksBridge.spaceRestrictionMap t ht) ZF hZF_eq]
    have hdeg := Stacks.AlgebraicGeometry.Space.finrank_residueFieldHom_eq_residueDegree_of_isOpenImmersion
      D.site D.base D.base_mem hF.1 hG.1 (D.isDecentSpace_of_isGood sF hF)
      (D.isDecentSpace_of_isGood sG hG) (StacksBridge.spaceRestrictionMap t ht)
      (Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem (yoneda.obj CA) cA aA) CA CB cA cB
      hcA hcB hlift hcomm (genericPoint A) (by rw [haA])
    rw [hmap_h] at hdeg
    exact hdeg

end HodgeAtoms.Stack
