module

public meta import HodgeAtoms.Blueprint.Attr

public import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpace
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjTwistTensorPow
public import StacksFrontier.AlgebraicGeometry.UnboundedDerivedDirectImage.QuasiCoherence
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.TwistByInvertible
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceBaseChange.Basic

import StacksFrontier.AlgebraicGeometry.Perfect.RelativelyPerfectProperPushforwardBaseChange
import StacksFrontier.AlgebraicGeometry.Perfect.RelativelyPerfectPerfectObjectsCanonical
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.PseudoCoherentThree.PseudoCoherentByPseudoCoherentTwists
import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.Vanishing

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Stacks Stacks.Chow
open Stacks.AlgebraicGeometry (projectiveSpaceOver derivedPushforwardModules)
open Stacks.AlgebraicGeometry.ProjTwistTensorPow (twistOver)
open Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)
open Stacks.Cohomology.PerfectComplexes (IsPerfect)
open Stacks.AlgebraicGeometry (projectiveSpaceOverMap)

universe u

namespace HodgeAtoms.SchemeGRR

attribute [local instance 10000] HasDerivedCategory.standard

/-- **Base change for vanishing of a twisted pushforward on projective space**: if the
derived pushforward along `ℙⁿ_T ⟶ T` of the twist of a perfect complex `K` by `𝒪(i)` is
zero, then after base change along an open immersion `g : V ⟶ T`, the derived pushforward
along `ℙⁿ_V ⟶ V` of the twist of the derived pullback of `K` is zero. -/
theorem projectionTwistBaseChange (T : Scheme.{u}) (n : ℕ)
    [Flat (projectiveSpaceOver n T ↘ T)] [IsProper (projectiveSpaceOver n T ↘ T)]
    (K : DerivedCategory (projectiveSpaceOver n T).Modules)
    (hK : IsPerfect (X := (projectiveSpaceOver n T).toRingedSpace) K) (i : ℤ)
    (h : IsZero ((derivedPushforwardModules (projectiveSpaceOver n T ↘ T)).obj
      (derivedTwist K (twistOver n T i)))) (V : Scheme.{u}) (g : V ⟶ T) [IsOpenImmersion g] :
    IsZero ((derivedPushforwardModules (projectiveSpaceOver n V ↘ V)).obj
      (derivedTwist ((derivedPullback (projectiveSpaceOverMap n g).toLRSHom.toShHom).obj K)
        (twistOver n V i))) := by
  have hKtw : IsPerfect (X := (projectiveSpaceOver n T).toRingedSpace)
      (derivedTwist K (twistOver n T i)) :=
    Stacks.Chow.isPerfect_derivedTwist hK (twistOver n T i)
  -- The twisted complex is perfect relative to the projection (which is flat and
  -- locally of finite presentation), so the proper-pushforward base-change theorem
  -- applies to it. The locally-of-finite-presentation instance for the projection is
  -- `Stacks.AlgebraicGeometry.locallyOfFinitePresentation_projectiveSpaceOver`.
  have hrel := Stacks.AlgebraicGeometry.Scheme.Hom.isPerfectRelativeTo_canonical_of_isPerfect
    (projectiveSpaceOver n T ↘ T) (derivedTwist K (twistOver n T i)) hKtw
  have sq := Stacks.AlgebraicGeometry.isPullback_projectiveSpaceOverMap n g
  have hiso := (Stacks.AlgebraicGeometry.RelativelyPerfectProperPushforward.isPerfect_derivedPushforward_and_isIso_derivedBaseChangeMap
    (projectiveSpaceOver n T ↘ T) (derivedTwist K (twistOver n T i)) hrel).2
    g (projectiveSpaceOver n V ↘ V) (projectiveSpaceOverMap n g) sq
  have ebc : (derivedPullback g.toLRSHom.toShHom).obj
        ((derivedPushforwardModules (projectiveSpaceOver n T ↘ T)).obj
          (derivedTwist K (twistOver n T i))) ≅
      (derivedPushforwardModules (projectiveSpaceOver n V ↘ V)).obj
        ((derivedPullback (projectiveSpaceOverMap n g).toLRSHom.toShHom).obj
          (derivedTwist K (twistOver n T i))) :=
    @CategoryTheory.asIso _ _ _ _ _ hiso
  -- Transport of the twist second factor along `twistOverPullbackIso`, through
  -- `Q.obj (singleZero -)` in the derived tensor product.
  have htransport : derivedTwist
        ((derivedPullback (projectiveSpaceOverMap n g).toLRSHom.toShHom).obj K)
        ((AlgebraicGeometry.Scheme.Modules.pullback (projectiveSpaceOverMap n g)).obj
          (twistOver n T i)) ≅
      derivedTwist
        ((derivedPullback (projectiveSpaceOverMap n g).toLRSHom.toShHom).obj K)
        (twistOver n V i) :=
    ((Stacks.DerivedTensor.RingedSite.derivedTensorProductFunctor
        (projectiveSpaceOver n V).sheaf).obj
      ((derivedPullback (projectiveSpaceOverMap n g).toLRSHom.toShHom).obj K)).mapIso
      (DerivedCategory.Q.mapIso
        ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).mapIso
          (Stacks.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.twistOverPullbackIso n g i)))
  -- Derived pullback commutes with twist, then transport the second factor.
  have htwistiso : (derivedPullback (projectiveSpaceOverMap n g).toLRSHom.toShHom).obj
        (derivedTwist K (twistOver n T i)) ≅
      derivedTwist ((derivedPullback (projectiveSpaceOverMap n g).toLRSHom.toShHom).obj K)
        (twistOver n V i) :=
    Stacks.Chow.derivedPullbackDerivedTwistIso (projectiveSpaceOverMap n g) K
      (twistOver n T i) ≪≫ htransport
  -- The source of the base-change iso is the pullback of the vanishing pushforward.
  have hzeroL : IsZero ((derivedPullback g.toLRSHom.toShHom).obj
        ((derivedPushforwardModules (projectiveSpaceOver n T ↘ T)).obj
          (derivedTwist K (twistOver n T i)))) :=
    CategoryTheory.Functor.map_isZero _ h
  have hzeroM : IsZero ((derivedPushforwardModules (projectiveSpaceOver n V ↘ V)).obj
        ((derivedPullback (projectiveSpaceOverMap n g).toLRSHom.toShHom).obj
          (derivedTwist K (twistOver n T i)))) :=
    hzeroL.of_iso ebc.symm
  exact hzeroM.of_iso
    ((derivedPushforwardModules (projectiveSpaceOver n V ↘ V)).mapIso htwistiso.symm)

end HodgeAtoms.SchemeGRR
