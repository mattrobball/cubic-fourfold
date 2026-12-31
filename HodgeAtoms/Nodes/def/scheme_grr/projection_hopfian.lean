module

public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.PerfectTwist
public import StacksFrontier.AlgebraicGeometry.Duality.ProjectiveSpace.DerivedPushforwardTwist
public import StacksFrontier.AlgebraicGeometry.UnboundedDerivedDirectImage.QuasiCoherence

import StacksFrontier.AlgebraicGeometry.Perfect.DerivedStalkPseudoCoherent
import StacksFrontier.AlgebraicGeometry.Perfect.PseudoCoherentComplex.LocallyFiniteCohomology
import StacksFrontier.AlgebraicGeometry.PullbackTensorIso.Basic
import Mathlib.RingTheory.Noetherian.Orzech

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Stacks Stacks.Chow
open Stacks.AlgebraicGeometry (projectiveSpaceOver)
open Stacks.AlgebraicGeometry.ProjTwistTensorPow (twistOver)
open Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)
open Stacks.Cohomology.PerfectComplexes (IsPerfect)
open scoped TensorProduct
open Stacks.AlgebraicGeometry (derivedPushforwardModules)
universe u
attribute [local instance 10000] HasDerivedCategory.standard

namespace HodgeAtoms.SchemeGRR

theorem projectionHopfian (T : Scheme.{u}) [IsLocallyNoetherian T]
    (K : DerivedCategory T.Modules) (hK : IsPerfect (X := T.toRingedSpace) K)
    (f g : K ⟶ K) (h : g ≫ f = 𝟙 K) : IsIso f := by
  refine (DerivedCategory.isIso_iff T.Modules f).2 fun i => ?_
  let H := DerivedCategory.homologyFunctor T.Modules i
  have hc := Stacks.AlgebraicGeometry.PerfectCohomology.isCoherent_homology T K hK i
  refine Stacks.PullbackTensorIso.isIso_of_isIso_stalkFunctor_map T.ringCatSheaf (H.map f) fun x => ?_
  let S := Stacks.AlgebraicGeometry.SheafOfModules.stalkFunctor T.ringCatSheaf x
  have hfin := Stacks.AlgebraicGeometry.DerivedStalk.module_finite_stalkFunctor_obj_of_isCoherent
    T (H.obj K) hc x
  have hnoeth : IsNoetherianRing (ToType (TopCat.Presheaf.stalk T.ringCatSheaf.obj x)) :=
    isNoetherianRing_of_ringEquiv _ (SemilinearStalk.commStalkRingEquiv T.presheaf x).symm
  let a := S.map (H.map f)
  let b := S.map (H.map g)
  have hb : b ≫ a = 𝟙 _ := by
    exact ((H ⋙ S).map_comp g f).symm.trans
      ((congrArg (H ⋙ S).map h).trans ((H ⋙ S).map_id K))
  have hs : Function.Surjective a := fun y => ⟨b y, ConcreteCategory.congr_hom hb y⟩
  exact (ConcreteCategory.isIso_iff_bijective a).2
    ⟨IsNoetherian.injective_of_surjective_endomorphism a.hom hs, hs⟩

end HodgeAtoms.SchemeGRR
