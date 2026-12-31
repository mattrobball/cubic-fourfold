module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.quasi_separated_toYoneda_id
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_finite_type
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_is_algebraic
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.PrivateChow.FieldSpaceSituation
public import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartSmallerBase
import StacksFrontier.AlgebraicGeometry.Spaces.ProperSmallerBase
import StacksFrontier.AlgebraicGeometry.Spaces.HigherDirectImageUniformBound

/-!
# The restriction of a finite-type algebraic space over a field is good, quasi-compact, and has compact points

One-space step of
`def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.space_coarse_core_data`:
let `F` be a TauCeti algebraic space over `Spec K`, quasi-separated and of finite type over
`Spec K`, with an étale presentation whose scheme lies in a big fppf site `B` containing
`Spec K`. Then the restriction of `F` to the big fppf site of `Spec K` is an algebraic space
separated... (quasi-separated and locally of finite type) over the field dimension situation:
its structure morphism is good. Moreover the identity of the restriction is quasi-compact and
its space of points is compact, so every cycle on it has finite support
(`finite_support_of_compactSpace`). Applied to the coarse moduli spaces `MX, MY, MZ` in
`space_coarse_core_data`.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

attribute [local instance] Stacks.AlgebraicGeometry.Space.pointTopology

namespace HodgeAtoms.Stack

universe u

/-- The restriction of a quasi-separated finite-type algebraic space over `Spec K` with a
presentation in `B` is good over the field dimension situation, its identity is quasi-compact,
and its points are compact: see the file docstring. -/
@[blueprint "space_restriction_good"]
theorem spaceRestrictionGood {K : Type u} [Field K] (B : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (hk : B.Contains (Spec (CommRingCat.of K)))
    {F : SchemePresheaf.{u}} (hF : Spaces.IsAlgebraicSpace F)
    (q : F ⟶ yoneda.obj (Spec (CommRingCat.of K)))
    (π : EtalePresentation F) (hπ : B.Contains π.U)
    (hqQS : dmFiniteTypeProperStacks.IsQuasiSeparatedHom q)
    (hqFT : IsQuasiCompactHom q ∧ HoldsViaSome @LocallyOfFiniteType q) :
    (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk).IsGood
        (Stacks.AlgebraicGeometry.Space.toYonedaId B (Spec (CommRingCat.of K)) hk
          (StacksBridge.spaceRestriction B (Spec (CommRingCat.of K)) hk F q).toFunctor) ∧
      Stacks.AlgebraicGeometry.Space.IsQuasiCompact B (Spec (CommRingCat.of K)) hk
        (𝟙 (StacksBridge.spaceRestriction B (Spec (CommRingCat.of K)) hk F q).toFunctor) ∧
      CompactSpace (Stacks.AlgebraicGeometry.Space.points B (Spec (CommRingCat.of K)) hk
        (StacksBridge.spaceRestriction B (Spec (CommRingCat.of K)) hk F q).toFunctor) := by
  classical
  set X' := (StacksBridge.spaceRestriction B (Spec (CommRingCat.of K)) hk F q).toFunctor with hX'def
  have halg : Stacks.AlgebraicGeometry.IsAlgebraicSpace B (Spec (CommRingCat.of K)) hk X' :=
    StacksBridge.isAlgebraicSpace_spaceRestriction B _ hk F hF q π hπ
  have hQS : Stacks.AlgebraicGeometry.Space.IsQuasiSeparated B (Spec (CommRingCat.of K)) hk
      (Stacks.AlgebraicGeometry.Space.toYonedaId B (Spec (CommRingCat.of K)) hk X') :=
    StacksBridge.isQuasiSeparated_toYonedaId_of_isQuasiSeparatedHom B _ hk F hF q halg hqQS
  have hfin : Stacks.AlgebraicGeometry.Space.IsFiniteType B (Spec (CommRingCat.of K)) hk
      (Stacks.AlgebraicGeometry.Space.toYonedaId B (Spec (CommRingCat.of K)) hk X') := by
    have h1 := (StacksBridge.isFiniteType_iff_isFiniteType_spaceRestriction B
      (Spec (CommRingCat.of K)) hk (Over.mk (𝟙 (B.obj hk))) F hF q π hπ halg).mp hqFT
    have heq := Stacks.AlgebraicGeometry.Space.relocalizeToYoneda_eq B (Spec (CommRingCat.of K))
      (Spec (CommRingCat.of K)) hk hk (𝟙 (B.obj hk)) ⟨X', halg⟩
    have hcomp := (Stacks.AlgebraicGeometry.Space.isFiniteType_isIso_comp_iff B
      (Spec (CommRingCat.of K)) hk
      ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctorForgetIso B (Spec (CommRingCat.of K))
        (Spec (CommRingCat.of K)) hk hk (𝟙 (B.obj hk))).inv.app ⟨X', halg⟩)
      (((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B (Spec (CommRingCat.of K))
        (Spec (CommRingCat.of K)) hk hk (𝟙 (B.obj hk))).obj ⟨X', halg⟩).obj.hom)).symm
    rw [heq] at hcomp
    exact (hcomp.trans (Stacks.AlgebraicGeometry.Space.isFiniteType_relocalizeToYoneda_iff B
      (Spec (CommRingCat.of K)) (Spec (CommRingCat.of K)) hk hk (𝟙 (B.obj hk)) X')).mp h1
  have hterm : Stacks.AlgebraicGeometry.Space.IsQuasiCompactSpace B (Spec (CommRingCat.of K)) hk
      (yoneda.obj (Over.mk (𝟙 (B.obj hk)))) :=
    Stacks.AlgebraicGeometry.Space.isQuasiCompact_yoneda_of_compact B _ hk _ inferInstance
  have hXqc : Stacks.AlgebraicGeometry.Space.IsQuasiCompactSpace B (Spec (CommRingCat.of K)) hk X' :=
    Stacks.AlgebraicGeometry.Space.isQuasiCompactSpace_of_isQuasiCompact B
      (Spec (CommRingCat.of K)) hk
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B _ hk _) hterm
      (Stacks.AlgebraicGeometry.Space.toYonedaId B (Spec (CommRingCat.of K)) hk X') hfin.2
  refine ⟨⟨halg, hQS, hfin.1⟩, ?_,
    Stacks.AlgebraicGeometry.Space.compactSpace_points_of_isQuasiCompactSpace B _ hk halg hXqc⟩
  intro Z hZ hZqc g
  haveI : IsIso (Limits.pullback.fst g (𝟙 X')) :=
    (IsPullback.of_hasPullback g (𝟙 X')).isIso_fst_of_isIso
  exact Stacks.AlgebraicGeometry.Space.IsQuasiCompactSpace.of_iso B _ hk hZqc
    (asIso (Limits.pullback.fst g (𝟙 X'))).symm

end HodgeAtoms.Stack
