module

public meta import HodgeAtoms.Blueprint.Attr

public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.TwistByInvertible
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjTwistTensorPow
public import StacksFrontier.AlgebraicGeometry.Duality.ProjectiveSpace.DerivedPushforwardTwist
public import StacksFrontier.AlgebraicGeometry.UnboundedDerivedDirectImage.QuasiCoherence
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.DerivedSymmetryAndUnit
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.ExistenceOnARingedSite
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPushforward.ProjectionFormula
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPushforward.ProjectionFormulaLocalStrictlyPerfect
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPushforward.PullbackPushforwardAdjunction
public import StacksFrontier.AlgebraicGeometry.Perfect.RelativeExt.PartACore

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry (projectiveSpaceOver derivedPushforwardModules)
open Stacks.AlgebraicGeometry.ProjTwistTensorPow (twistOver)
open Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)
open Stacks.Cohomology.PerfectComplexes (IsPerfect)

universe u

namespace HodgeAtoms.SchemeGRR

attribute [local instance 10000] HasDerivedCategory.standard

/-- **Negative twists on projective space push forward to zero**: for `0 < j ≤ n` and
`E` perfect on `T`, `Rπ_*(Lπ^*E ⊗^L 𝒪(-j)) = 0` for `π : ℙⁿ_T → T`, by the vanishing
`Rπ_*𝒪(-j) = 0` and the projection formula. -/
theorem projectionTwistNegative (T : Scheme.{u}) (n j : ℕ) (h : 0 < j) (hj : j ≤ n)
    (E : DerivedCategory T.Modules) (hE : IsPerfect (X := T.toRingedSpace) E) :
    let π := projectiveSpaceOver n T ↘ T
    IsZero ((derivedPushforwardModules π).obj
      (derivedTwist ((derivedPullback π.toLRSHom.toShHom).obj E) (twistOver n T (-(j : ℤ))))) := by
  show IsZero ((derivedPushforwardModules (projectiveSpaceOver n T ↘ T)).obj
    (derivedTwist ((derivedPullback (projectiveSpaceOver n T ↘ T).toLRSHom.toShHom).obj E)
      (twistOver n T (-(j : ℤ)))))
  cases n with
  | zero => exfalso; omega
  | succ m =>
    have hvan : IsZero ((Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward
          (projectiveSpaceOver (m + 1) T ↘ T).toLRSHom.toShHom).obj
        ((DerivedCategory.singleFunctor _ 0).obj (twistOver (m + 1) T (-(j : ℤ))))) :=
      Stacks.Duality.ProjectiveSpace.isZero_derivedPushforward_twistOver m T
        (d := -(j : ℤ)) (by omega) (by omega)
    have key : ∀ {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
        (S : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)))
        (E' : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y))),
        IsPerfect (X := Y) E' →
        IsIso (Stacks.Cohomology.DerivedProjectionFormula.projectionFormulaMap f S E') := by
      intro X Y f S E' hE'
      exact Stacks.Cohomology.DerivedProjectionFormula.isIso_projectionFormulaMap_of_isPerfect
        f S E' hE'
    haveI : IsIso (Stacks.Cohomology.DerivedProjectionFormula.projectionFormulaMap
          (projectiveSpaceOver (m + 1) T ↘ T).toLRSHom.toShHom
          ((DerivedCategory.singleFunctor _ 0).obj (twistOver (m + 1) T (-(j : ℤ)))) E) :=
      key (projectiveSpaceOver (m + 1) T ↘ T).toLRSHom.toShHom
        ((DerivedCategory.singleFunctor _ 0).obj (twistOver (m + 1) T (-(j : ℤ)))) E hE
    haveI : ((Stacks.DerivedTensor.RingedSite.derivedTensorProductFunctor
          (AlgebraicGeometry.SheafedSpace.sheaf T.toRingedSpace)).flip.obj E).Additive :=
      Stacks.Cohomology.RelativeExt.derivedTensorFlipObj_additive T.toRingedSpace E
    have hzeroLHS : IsZero (((Stacks.DerivedTensor.RingedSite.derivedTensorProductFunctor
            (AlgebraicGeometry.SheafedSpace.sheaf T.toRingedSpace)).obj
          ((Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward
            (projectiveSpaceOver (m + 1) T ↘ T).toLRSHom.toShHom).obj
            ((DerivedCategory.singleFunctor _ 0).obj (twistOver (m + 1) T (-(j : ℤ)))))).obj E) :=
      CategoryTheory.Functor.map_isZero
        ((Stacks.DerivedTensor.RingedSite.derivedTensorProductFunctor
          (AlgebraicGeometry.SheafedSpace.sheaf T.toRingedSpace)).flip.obj E) hvan
    have hzeroRHS : IsZero ((Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward
          (projectiveSpaceOver (m + 1) T ↘ T).toLRSHom.toShHom).obj
        (((Stacks.DerivedTensor.RingedSite.derivedTensorProductFunctor
            (AlgebraicGeometry.SheafedSpace.sheaf
              (projectiveSpaceOver (m + 1) T).toRingedSpace)).obj
          ((DerivedCategory.singleFunctor _ 0).obj (twistOver (m + 1) T (-(j : ℤ))))).obj
          ((derivedPullback (projectiveSpaceOver (m + 1) T ↘ T).toLRSHom.toShHom).obj E))) :=
      hzeroLHS.of_iso (CategoryTheory.asIso
        (Stacks.Cohomology.DerivedProjectionFormula.projectionFormulaMap
          (projectiveSpaceOver (m + 1) T ↘ T).toLRSHom.toShHom
          ((DerivedCategory.singleFunctor _ 0).obj (twistOver (m + 1) T (-(j : ℤ)))) E)).symm
    have hbraid := (Stacks.DerivedTensor.RingedSite.canonicalDerivedTensorProduct
        (AlgebraicGeometry.SheafedSpace.sheaf (projectiveSpaceOver (m + 1) T).toRingedSpace)).braidingIso
      (projectiveSpaceOver (m + 1) T).toRingedSpace.ringedSite
      ((DerivedCategory.singleFunctor _ 0).obj (twistOver (m + 1) T (-(j : ℤ))))
      ((derivedPullback (projectiveSpaceOver (m + 1) T ↘ T).toLRSHom.toShHom).obj E)
    exact hzeroRHS.of_iso ((Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward
      (projectiveSpaceOver (m + 1) T ↘ T).toLRSHom.toShHom).mapIso hbraid.symm)

end HodgeAtoms.SchemeGRR
