module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.operations
public import TauCeti.RingTheory.PowerSeries.MultiplicativeSequence
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.RingTheory.PowerSeries.Inverse

public import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.RegularImmersionDeformationChernQ

import StacksFrontier.AlgebraicGeometry.DerivedVarieties.NoDeformations.CaseIKernelVanishing
import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.ModificationTensor
import StacksFrontier.AlgebraicGeometry.PseudoCoherent.ThickeningQuasicoherent
import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.BabyCaseWhitney
import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.BabyCaseTensor
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.DerivedTensor
import StacksFrontier.AlgebraicGeometry.DerivedQCoh.StructureSheafAsADerivedUnit
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Pullback
import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.DerivedSymmetryAndUnit
public noncomputable section
open Stacks.ProjectiveCompletion

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open scoped TensorProduct
open Stacks.DerivedTensor.RingedSite (derivedTensorProductFunctor)
open Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)

universe u

namespace HodgeAtoms.SchemeGRR

attribute [local instance 10000] HasDerivedCategory.standard

/-- For a closed immersion into a scheme over Z, the derived restriction of the direct image of a bundle pulled from Z is the tensor product of the pulled back bundle with the derived restriction of the direct image of the structure sheaf. -/
theorem zeroSectionTwistIso {P T Y Z W : Scheme.{u}} (i : W ⟶ P) [IsClosedImmersion i]
    (π : P ⟶ Z) (u : T ⟶ P) (v : T ⟶ Y) (y : Y ⟶ Z) (h : v ≫ y = u ≫ π)
    (G : Z.Modules) [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u,u,u} G] :
    Nonempty ((derivedPullback u.toLRSHom.toShHom).obj
      ((DerivedCategory.singleFunctor P.Modules 0).obj
        ((Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback (i ≫ π)).obj G))) ≅
      ((derivedTensorProductFunctor T.sheaf).obj
        ((derivedPullback v.toLRSHom.toShHom).obj ((DerivedCategory.singleFunctor Y.Modules 0).obj
          ((Scheme.Modules.pullback y).obj G)))).obj
        ((derivedPullback u.toLRSHom.toShHom).obj ((DerivedCategory.singleFunctor P.Modules 0).obj
          ((Scheme.Modules.pushforward i).obj (_root_.SheafOfModules.unit W.ringCatSheaf))))) := by
  haveI : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.pullback π).obj G) :=
    Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.pullback_scheme π G inferInstance
  haveI : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.pullback y).obj G) :=
    Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.pullback_scheme y G inferInstance
  haveI : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.pullback i).obj ((Scheme.Modules.pullback π).obj G)) :=
    Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.pullback_scheme i
      ((Scheme.Modules.pullback π).obj G) inferInstance
  have hPF := (Stacks.AlgebraicGeometry.closedImmersionProjectionFormulaIso i
    ((DerivedCategory.singleFunctor W.Modules 0).obj
      (_root_.SheafOfModules.unit W.ringCatSheaf))
    ((derivedPullback π.toLRSHom.toShHom).obj
      ((DerivedCategory.singleFunctor Z.Modules 0).obj G)))
  have hInner1 := (Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward
      i.toLRSHom.toShHom).mapIso
    (Stacks.RingedSpace.derivedTensorLeftUnitIso W.toRingedSpace
      ((derivedPullback i.toLRSHom.toShHom).obj
        ((derivedPullback π.toLRSHom.toShHom).obj
          ((DerivedCategory.singleFunctor Z.Modules 0).obj G))))
  have hInner2 := (Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward
      i.toLRSHom.toShHom).mapIso
    (((derivedPullback i.toLRSHom.toShHom).mapIso
        (Stacks.Chow.derivedPullbackSingleIsoOfIsFiniteLocallyFree π G)) ≪≫
      (Stacks.Chow.derivedPullbackSingleIsoOfIsFiniteLocallyFree i
        ((Scheme.Modules.pullback π).obj G)) ≪≫
      ((DerivedCategory.singleFunctor W.Modules 0).mapIso
        ((Scheme.Modules.pullbackComp i π).app G)))
  have hInner3 := Stacks.Thickenings.derivedPushforwardSingleIso i.toLRSHom.toShHom
    i.isClosedEmbedding ((Scheme.Modules.pullback (i ≫ π)).obj G)
  have hInner : ((DerivedCategory.singleFunctor P.Modules 0).obj
        ((Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback (i ≫ π)).obj G))) ≅
      ((derivedTensorProductFunctor (SheafedSpace.sheaf P.toRingedSpace)).obj
        ((Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward
          i.toLRSHom.toShHom).obj
          ((DerivedCategory.singleFunctor W.Modules 0).obj
            (_root_.SheafOfModules.unit W.ringCatSheaf)))).obj
        ((derivedPullback π.toLRSHom.toShHom).obj
          ((DerivedCategory.singleFunctor Z.Modules 0).obj G)) := by
    refine hInner3.symm.trans (hInner2.symm.trans (hInner1.symm.trans ?_))
    convert hPF.symm using 2 <;> rfl
  have hOut1 := (derivedPullback u.toLRSHom.toShHom).mapIso hInner
  have hOut2 := Stacks.Chow.derivedPullbackDerivedTensorIso u
    ((Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward
      i.toLRSHom.toShHom).obj
      ((DerivedCategory.singleFunctor W.Modules 0).obj
        (_root_.SheafOfModules.unit W.ringCatSheaf)))
    ((derivedPullback π.toLRSHom.toShHom).obj
      ((DerivedCategory.singleFunctor Z.Modules 0).obj G))
  have hG1 := (derivedPullback u.toLRSHom.toShHom).mapIso
    (Stacks.Thickenings.derivedPushforwardSingleIso i.toLRSHom.toShHom
      i.isClosedEmbedding (_root_.SheafOfModules.unit W.ringCatSheaf))
  have hG2 := Stacks.Chow.derivedPullbackCompIsoOfScheme u π _ ≪≫
    eqToIso (congrArg (fun f : T ⟶ Z => (derivedPullback f.toLRSHom.toShHom).obj
      ((DerivedCategory.singleFunctor Z.Modules 0).obj G)) h.symm) ≪≫
    (Stacks.Chow.derivedPullbackCompIsoOfScheme v y _).symm ≪≫
    (derivedPullback v.toLRSHom.toShHom).mapIso
      (Stacks.Chow.derivedPullbackSingleIsoOfIsFiniteLocallyFree y G)
  have hOut3 := Stacks.Chow.derivedTensorMapIso hG1 hG2
  have hBraid := (Stacks.DerivedTensor.RingedSite.canonicalDerivedTensorProduct T.sheaf).braidingIso
    (AlgebraicGeometry.RingedSpace.ringedSite T.toRingedSpace)
    ((derivedPullback u.toLRSHom.toShHom).obj
      ((DerivedCategory.singleFunctor P.Modules 0).obj
        ((Scheme.Modules.pushforward i).obj (_root_.SheafOfModules.unit W.ringCatSheaf))))
    ((derivedPullback v.toLRSHom.toShHom).obj
      ((DerivedCategory.singleFunctor Y.Modules 0).obj
        ((Scheme.Modules.pullback y).obj G)))
  exact ⟨hOut1 ≪≫ hOut2 ≪≫ hOut3 ≪≫ hBraid⟩

end HodgeAtoms.SchemeGRR
