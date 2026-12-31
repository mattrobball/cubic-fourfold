module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.operations
public import TauCeti.RingTheory.PowerSeries.MultiplicativeSequence
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.RingTheory.PowerSeries.Inverse

public import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.RegularImmersionDeformationChernQ
import StacksFrontier.AlgebraicGeometry.Chow.ZeroSectionKoszul.TopChernCapBaseChange
import StacksFrontier.AlgebraicGeometry.Chow.MinusAdamsOperator
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.DualSectionsInfinitesimal
import StacksFrontier.AlgebraicGeometry.Chow.SplittingPrinciple.ChernRootsTotal
import StacksFrontier.AlgebraicGeometry.Modules.DualFiniteLocallyFreeReflexive
import StacksFrontier.AlgebraicGeometry.Chow.SubbundleTopChern.DualBundleBaseChange
import StacksFrontier.AlgebraicGeometry.Chow.SubbundleTopChern.RankOne
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.TwistByInvertible
import StacksFrontier.AlgebraicGeometry.StalkFreeBridge.StalkFree

public noncomputable section
open Stacks.ProjectiveCompletion

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

attribute [local instance 10000] HasDerivedCategory.standard

/-- The dual of the pulled back Koszul module is the pulled back normal bundle tensored with the positive twist. -/
theorem koszulPullbackDualIso (C : ChowSituation.{u}) {Z Y : Scheme.{u}} (sZ : Z ⟶ C.S)
    [LocallyOfFiniteType sZ] [CompactSpace Z] (y : Y ⟶ Z) [LocallyOfFiniteType y] [CompactSpace Y]
    (A : Z.Modules) {r : ℕ} [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} A r]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} A] (N : Z.Modules)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} N] (eN : N ≅ A)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} ((Scheme.Modules.pullback y).obj N)] :
    let B : Z.Modules := dualSheaf A
    let π := projectiveCompletionProj B
    let u := pullback.snd y π
    let v := pullback.fst y π
    Nonempty (dualSheaf ((Scheme.Modules.pullback u).obj (koszulModule B)) ≅
      ((Stacks.SheafOfModules.Tensor.sheafTensor (pullback y π).sheaf).obj
        ((Scheme.Modules.pullback v).obj ((Scheme.Modules.pullback y).obj N))).obj
        ((Scheme.Modules.pullback u).obj (bundleTwist (completionModule B)))) := by
  intro B π u v
  have hB : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} B :=
    Stacks.Chow.isFiniteLocallyFree_dualSheaf' A
  haveI := hB
  have hT0 : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      (bundleTwist (completionModule B)) := by
    haveI := Stacks.Chow.isFiniteLocallyFreeOfRank_one_of_isInvertible
      (bundleTwist (completionModule B))
    exact AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree
      (bundleTwist (completionModule B)) 1
  have hT : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.pullback u).obj (bundleTwist (completionModule B))) := by
    haveI := hT0
    infer_instance
  have hDT : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      (dualSheaf ((Scheme.Modules.pullback u).obj (bundleTwist (completionModule B)))) := by
    haveI := hT
    infer_instance
  have hMB : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.pullback y).obj B) := by
    haveI := hB
    infer_instance
  have hM : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.pullback v).obj ((Scheme.Modules.pullback y).obj B)) := by
    haveI := hMB
    infer_instance
  have hMF : Stacks.FiniteLocallyFree.IsFiniteLocallyFree
      (R := (Limits.pullback y π).ringCatSheaf)
      ((Scheme.Modules.pullback v).obj ((Scheme.Modules.pullback y).obj B)) := by
    haveI := hM
    exact Stacks.StalkFreeBridge.finiteLocallyFree_isFiniteLocallyFree _
  have hDTF : Stacks.FiniteLocallyFree.IsFiniteLocallyFree
      (R := (Limits.pullback y π).ringCatSheaf)
      (dualSheaf ((Scheme.Modules.pullback u).obj (bundleTwist (completionModule B)))) := by
    haveI := hDT
    exact Stacks.StalkFreeBridge.finiteLocallyFree_isFiniteLocallyFree _
  haveI : IsIso (toDoubleDual A) :=
    Stacks.AlgebraicGeometry.ReflexiveModules.isIso_toDoubleDual_of_isFiniteLocallyFree A
  haveI : IsIso (toDoubleDual ((Scheme.Modules.pullback u).obj
      (bundleTwist (completionModule B)))) := by
    haveI := hT
    exact Stacks.AlgebraicGeometry.ReflexiveModules.isIso_toDoubleDual_of_isFiniteLocallyFree _
  have eT : dualSheaf (dualSheaf ((Scheme.Modules.pullback u).obj
        (bundleTwist (completionModule B))))
      ≅ (Scheme.Modules.pullback u).obj (bundleTwist (completionModule B)) :=
    (asIso (toDoubleDual _)).symm
  have eM : dualSheaf ((Scheme.Modules.pullback v).obj ((Scheme.Modules.pullback y).obj B))
      ≅ (Scheme.Modules.pullback v).obj ((Scheme.Modules.pullback y).obj N) :=
    (Stacks.FundamentalGroup.pullbackDualSheafIso v _ hMB).symm ≪≫
      (Scheme.Modules.pullback v).mapIso
        ((Stacks.FundamentalGroup.pullbackDualSheafIso y B hB).symm ≪≫
          (Scheme.Modules.pullback y).mapIso ((asIso (toDoubleDual A)).symm ≪≫ eN.symm))
  refine ⟨((Stacks.AlgebraicGeometry.ReflexiveModules.dualFunctor
      (Limits.pullback y π)).mapIso (pullbackKoszulModuleIso y B).op).symm ≪≫
    Stacks.AlgebraicGeometry.VectorBundleKZero.dualSheaf_tensorObj_iso (Limits.pullback y π)
      ((Scheme.Modules.pullback v).obj ((Scheme.Modules.pullback y).obj B))
      (dualSheaf ((Scheme.Modules.pullback u).obj (bundleTwist (completionModule B)))) hMF hDTF ≪≫
    sheafTensorMapIso eT eM ≪≫ tensorObjSwap _ _⟩

end HodgeAtoms.SchemeGRR
