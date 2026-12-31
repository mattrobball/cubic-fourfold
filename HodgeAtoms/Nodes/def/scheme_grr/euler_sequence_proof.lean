module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.Relative
public import StacksFrontier.AlgebraicGeometry.Duality.ProjectiveSpace.DerivedPushforwardTwist
public import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.RegularImmersionStructureSheaf
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import StacksFrontier.AlgebraicGeometry.ProjEulerSequence.Exactness
import StacksFrontier.AlgebraicGeometry.Modules.PullbackLocallySplit
import StacksFrontier.AlgebraicGeometry.ProjectiveBundleCohomology.TopTrace
import StacksFrontier.AlgebraicGeometry.ProjTwistMono.Trivialized
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.BaseChange
import StacksFrontier.AlgebraicGeometry.Constructions.ProjTwistTensorPow
import StacksFrontier.AlgebraicGeometry.Perfect.Coherator.FlatPushforwardCoherator
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Pullback
import StacksFrontier.AlgebraicGeometry.Perfect.VectorBundleKGroup
import StacksFrontier.AlgebraicGeometry.ProjTrivialization.Basic
import Mathlib.CategoryTheory.Preadditive.Basic

/-! # The Euler sequence on a scheme over a relative projective space: proof -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.AlgebraicGeometry.ReflexiveModules
open Stacks.AlgebraicGeometry (projectiveSpaceOver)
open Stacks.AlgebraicGeometry.ProjTwistTensorPow (twistOver)

universe u

namespace HodgeAtoms.SchemeGRR

open Stacks.AlgebraicGeometry.ProjEulerSequence

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The pullback of the Euler sequence of the projective space of dimension `n` over `V` to a scheme
`X` over it. -/
@[blueprint "HodgeAtoms.SchemeGRR.eulerSequence_pullback"]
theorem eulerSequence_pullback {X V : Scheme.{u}} (n : ℕ) (i : X ⟶ projectiveSpaceOver n V) :
    ∃ S : ShortComplex X.Modules, S.ShortExact ∧
      Nonempty (S.X₁ ≅ (Scheme.Modules.pullback i).obj
        (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials (projectiveSpaceOver n V ↘ V))) ∧
      Nonempty (S.X₂ ≅ ⨁ fun _ : Fin (n + 1) =>
        dualSheaf ((Scheme.Modules.pullback i).obj (twistOver n V 1))) ∧
      Nonempty (S.X₃ ≅ (SheafOfModules.unit X.ringCatSheaf : X.Modules)) := by
  have instHB : HasBiproduct
      (fun j => (twistMinusOneFamily (ULift.{u} ℤ) n j :
        (Stacks.AlgebraicGeometry.projectiveSpaceAtUniverse.{u} n).Modules)) :=
    inferInstance
  haveI : (Scheme.Modules.pullback
      (projectiveSpaceOver.toIntegralAtUniverse n V)).Additive :=
    Stacks.AlgebraicGeometry.pullback_additive _
  haveI : (Scheme.Modules.pullback i).Additive :=
    Stacks.AlgebraicGeometry.pullback_additive i
  haveI : (Scheme.Modules.pullback
      (projectiveSpaceOver.toIntegralAtUniverse n V)).PreservesZeroMorphisms :=
    CategoryTheory.Functor.preservesZeroMorphisms_of_additive _
  haveI : (Scheme.Modules.pullback i).PreservesZeroMorphisms :=
    CategoryTheory.Functor.preservesZeroMorphisms_of_additive _
  have instPres0 : PreservesBiproductsOfShape (Fin (n + 1))
      (Scheme.Modules.pullback (projectiveSpaceOver.toIntegralAtUniverse n V)) :=
    inferInstance
  have instHZ : (Scheme.Modules.pullback
      (projectiveSpaceOver.toIntegralAtUniverse n V)).PreservesZeroMorphisms :=
    CategoryTheory.Functor.preservesZeroMorphisms_of_additive _
  have instPres := @CategoryTheory.Limits.PreservesBiproductsOfShape.preserves
    _ _ _ _ _ _ _ _ _ instPres0
    (fun j => (twistMinusOneFamily (ULift.{u} ℤ) n j :
      (Stacks.AlgebraicGeometry.projectiveSpaceAtUniverse.{u} n).Modules))
  set E' : ShortComplex (Stacks.AlgebraicGeometry.projectiveSpaceAtUniverse.{u} n).Modules :=
    ShortComplex.mk (eulerFirstArrow (ULift.{u} ℤ) n) (eulerSurjection (ULift.{u} ℤ) n)
      (eulerFirstArrow_comp_eulerSurjection (ULift.{u} ℤ) n) with hE'def
  have hE' : E'.ShortExact := shortExact_eulerSequence (ULift.{u} ℤ) n
  have inst1 : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      (R := (Stacks.AlgebraicGeometry.projectiveSpaceAtUniverse.{u} n).ringCatSheaf) E'.X₃ :=
    Stacks.AlgebraicGeometry.isFiniteLocallyFree_unit
      (Stacks.AlgebraicGeometry.projectiveSpaceAtUniverse.{u} n)
  have h1 := @Stacks.AlgebraicGeometry.Scheme.Modules.shortExact_map_pullback_of_isFiniteLocallyFree
    _ _ (projectiveSpaceOver.toIntegralAtUniverse n V) E' hE' inst1
  have inst2 := Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.pullback_scheme
    (projectiveSpaceOver.toIntegralAtUniverse n V)
    (SheafOfModules.unit
      (Stacks.AlgebraicGeometry.projectiveSpaceAtUniverse.{u} n).ringCatSheaf)
    (Stacks.AlgebraicGeometry.isFiniteLocallyFree_unit _)
  have h2 := @Stacks.AlgebraicGeometry.Scheme.Modules.shortExact_map_pullback_of_isFiniteLocallyFree
    _ _ i _ h1 inst2
  have hPB : CategoryTheory.IsPullback (projectiveSpaceOver.toIntegralAtUniverse n V)
      (projectiveSpaceOver n V ↘ V)
      (Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff (ULift.{u} ℤ) n)
      (AlgebraicGeometry.specULiftZIsTerminal.from V) := by
    have h := (CategoryTheory.IsPullback.of_hasPullback (terminal.from V)
      (terminal.from
        (Stacks.AlgebraicGeometry.projectiveSpaceAtUniverse.{u} n))).flip
    exact h.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (⟨AlgebraicGeometry.specULiftZIsTerminal.from _, terminal.from _,
        terminal.hom_ext _ _,
        AlgebraicGeometry.specULiftZIsTerminal.hom_ext _ _⟩)
      (by simp) (by rfl)
      (AlgebraicGeometry.specULiftZIsTerminal.hom_ext _ _)
      (AlgebraicGeometry.specULiftZIsTerminal.hom_ext _ _)
  have instIso : IsIso (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap
      (projectiveSpaceOver.toIntegralAtUniverse n V)
      (Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff (ULift.{u} ℤ) n)
      (projectiveSpaceOver n V ↘ V)
      (AlgebraicGeometry.specULiftZIsTerminal.from V) hPB.w) :=
    Stacks.AlgebraicGeometry.Scheme.Hom.isIso_relativeDifferentialsMap_of_isPullback
      _ _ _ _ hPB
  have iso1 : ((E'.map (Scheme.Modules.pullback
        (projectiveSpaceOver.toIntegralAtUniverse n V))).map
        (Scheme.Modules.pullback i)).X₁ ≅
      (Scheme.Modules.pullback i).obj
        (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials
          (projectiveSpaceOver n V ↘ V)) :=
    (Scheme.Modules.pullback i).mapIso (@asIso _ _ _ _ _ instIso)
  have iso3 : ((E'.map (Scheme.Modules.pullback
        (projectiveSpaceOver.toIntegralAtUniverse n V))).map
        (Scheme.Modules.pullback i)).X₃ ≅
      (SheafOfModules.unit X.ringCatSheaf : X.Modules) :=
    ((Scheme.Modules.pullback i).mapIso
      (Stacks.AlgebraicGeometry.ProjTwistMono.pullbackObjUnitIso
        (projectiveSpaceOver.toIntegralAtUniverse n V))) ≪≫
    Stacks.AlgebraicGeometry.ProjTwistMono.pullbackObjUnitIso i
  have isoDualX : ∀ _ : Fin (n + 1), (Scheme.Modules.pullback i).obj (twistOver n V (-1)) ≅
      dualSheaf ((Scheme.Modules.pullback i).obj (twistOver n V 1)) := fun _ =>
    Stacks.AlgebraicGeometry.ProjectiveBundleCohomology.isoDualSheaf_of_tensor_iso_unit
      ((Scheme.Modules.pullback i).obj (twistOver n V 1))
      ((Scheme.Modules.pullback i).obj (twistOver n V (-1)))
      ((Stacks.RelativeVeryAmple.pullbackTensorModulesIso i
          (twistOver n V (-1)) (twistOver n V 1)).symm ≪≫
        (Scheme.Modules.pullback i).mapIso
          (Stacks.AlgebraicGeometry.ProjTwistTensorPow.twistOverNegIsoUnit n V (-1)) ≪≫
        Stacks.AlgebraicGeometry.ProjTwistMono.pullbackObjUnitIso i)
  have isoA : (Scheme.Modules.pullback
        (projectiveSpaceOver.toIntegralAtUniverse n V)).obj E'.X₂ ≅
      ⨁ fun j => (Scheme.Modules.pullback
        (projectiveSpaceOver.toIntegralAtUniverse n V)).obj
        (twistMinusOneFamily (ULift.{u} ℤ) n j :
          (Stacks.AlgebraicGeometry.projectiveSpaceAtUniverse.{u} n).Modules) :=
    @Functor.mapBiproduct _ _ _ _ _ _ _ _ _ instHB instHZ instPres
  have isoB : (Scheme.Modules.pullback i).obj
        (⨁ fun j => (Scheme.Modules.pullback
          (projectiveSpaceOver.toIntegralAtUniverse n V)).obj
          (twistMinusOneFamily (ULift.{u} ℤ) n j :
            (Stacks.AlgebraicGeometry.projectiveSpaceAtUniverse.{u} n).Modules)) ≅
      ⨁ fun j => (Scheme.Modules.pullback i).obj
        ((Scheme.Modules.pullback (projectiveSpaceOver.toIntegralAtUniverse n V)).obj
          (twistMinusOneFamily (ULift.{u} ℤ) n j :
            (Stacks.AlgebraicGeometry.projectiveSpaceAtUniverse.{u} n).Modules)) :=
    Functor.mapBiproduct _ _
  have iso2 : ((E'.map (Scheme.Modules.pullback
        (projectiveSpaceOver.toIntegralAtUniverse n V))).map
        (Scheme.Modules.pullback i)).X₂ ≅
      ⨁ fun _ : Fin (n + 1) =>
        dualSheaf ((Scheme.Modules.pullback i).obj (twistOver n V 1)) :=
    ((Scheme.Modules.pullback i).mapIso isoA) ≪≫ isoB ≪≫ biproduct.mapIso isoDualX
  exact ⟨(E'.map (Scheme.Modules.pullback
      (projectiveSpaceOver.toIntegralAtUniverse n V))).map (Scheme.Modules.pullback i),
    h2, ⟨iso1⟩, ⟨iso2⟩, ⟨iso3⟩⟩

end HodgeAtoms.SchemeGRR
