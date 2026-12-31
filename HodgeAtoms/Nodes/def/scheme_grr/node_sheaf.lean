module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.operations
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.Triangle
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.PowerSumComplex
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.PerfectPowerSumChernCharacter
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.PerfectNewtonIdentities
import StacksFrontier.AlgebraicGeometry.Chow.AdamsOperator.WholeSchemeChernMaps
import StacksFrontier.AlgebraicGeometry.DerivedVarieties.FourierMukai.ProjectionDisplay
import StacksFrontier.AlgebraicGeometry.Blowup.Transform.FittingNormalForm
import StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.FibreStableTransitions
import StacksFrontier.AlgebraicGeometry.WeilDeRham.FieldBaseChangeChow

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

attribute [local instance 10000] HasDerivedCategory.standard

/-- The Chern character of the structure sheaf `Q` of the nodes along a test map `g : Y ⟶ X`,
from the conormal sequence `0 ⟶ N ⟶ P ⟶ Ω ⟶ 0`, the Euler sequence `0 ⟶ P ⟶ E ⟶ 𝒪 ⟶ 0` and the
sequence `0 ⟶ Ω ⟶ W ⟶ Q ⟶ 0`. -/
@[blueprint "scheme_grr.node_sheaf"]
theorem nodeSheaf_chernCharacter (C : ChowSituation.{u}) {X Y : Scheme.{u}} (sX : X ⟶ C.S)
    [LocallyOfFiniteType sX] [CompactSpace X] (g : Y ⟶ X) [LocallyOfFiniteType g]
    (S₁ S₂ S₃ : ShortComplex X.Modules) (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact)
    (h₃ : S₃.ShortExact) (e₁ : S₂.X₁ ≅ S₁.X₂) (e₂ : S₃.X₁ ≅ S₁.X₃)
    (e₃ : S₂.X₃ ≅ (SheafOfModules.unit X.ringCatSheaf : X.Modules))
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} S₁.X₁]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} S₁.X₂]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} S₂.X₂]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} S₃.X₂]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.pullback g).obj S₁.X₁)]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.pullback g).obj S₂.X₂)]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.pullback g).obj S₃.X₂)]
    (hQ : HasDefinedChernClasses ((DerivedCategory.singleFunctor X.Modules 0).obj S₃.X₃))
    (p : ℕ) :
    rationalChowCap C (gysinSystemOfInvertible C) (g ≫ sX) p
        (perfectChernCharacterComponent C (g ≫ sX) (hQ.derivedPullback g) p) =
      rationalChowCap C (gysinSystemOfInvertible C) (g ≫ sX) p
          (chernCharacterOfFiniteLocallyFree C (g ≫ sX) ((Scheme.Modules.pullback g).obj S₃.X₂) p) -
        rationalChowCap C (gysinSystemOfInvertible C) (g ≫ sX) p
          (chernCharacterOfFiniteLocallyFree C (g ≫ sX) ((Scheme.Modules.pullback g).obj S₂.X₂) p) +
        (if p = 0 then 1 else 0) +
        rationalChowCap C (gysinSystemOfInvertible C) (g ≫ sX) p
          (chernCharacterOfFiniteLocallyFree C (g ≫ sX)
            ((Scheme.Modules.pullback g).obj S₁.X₁) p) := by
  haveI : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} S₂.X₁ :=
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.of_iso e₁.symm
  haveI : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} S₂.X₃ :=
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.of_iso e₃.symm
  haveI : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.pullback g).obj (SheafOfModules.unit X.ringCatSheaf)) :=
    isFiniteLocallyFree_pullbackObj _ g
  have hdN : HasDefinedChernClasses ((DerivedCategory.singleFunctor X.Modules 0).obj S₁.X₁) :=
    ⟨singleFunctorPresentation S₁.X₁⟩
  have hdP : HasDefinedChernClasses ((DerivedCategory.singleFunctor X.Modules 0).obj S₁.X₂) :=
    ⟨singleFunctorPresentation S₁.X₂⟩
  have hdP₂ : HasDefinedChernClasses ((DerivedCategory.singleFunctor X.Modules 0).obj S₂.X₁) :=
    ⟨singleFunctorPresentation S₂.X₁⟩
  have hdE : HasDefinedChernClasses ((DerivedCategory.singleFunctor X.Modules 0).obj S₂.X₂) :=
    ⟨singleFunctorPresentation S₂.X₂⟩
  have hdO : HasDefinedChernClasses ((DerivedCategory.singleFunctor X.Modules 0).obj S₂.X₃) :=
    ⟨singleFunctorPresentation S₂.X₃⟩
  have hdW : HasDefinedChernClasses ((DerivedCategory.singleFunctor X.Modules 0).obj S₃.X₂) :=
    ⟨singleFunctorPresentation S₃.X₂⟩
  have hdU : HasDefinedChernClasses
      ((DerivedCategory.singleFunctor X.Modules 0).obj (SheafOfModules.unit X.ringCatSheaf)) :=
    ⟨singleFunctorPresentation _⟩
  have hpN : Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace)
      ((DerivedCategory.singleFunctor X.Modules 0).obj S₁.X₁) :=
    AlgebraicGeometry.isPerfect_single_of_isFiniteLocallyFree' S₁.X₁ inferInstance
  have hpP : Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace)
      ((DerivedCategory.singleFunctor X.Modules 0).obj S₁.X₂) :=
    AlgebraicGeometry.isPerfect_single_of_isFiniteLocallyFree' S₁.X₂ inferInstance
  have hpP₂ : Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace)
      ((DerivedCategory.singleFunctor X.Modules 0).obj S₂.X₁) :=
    AlgebraicGeometry.isPerfect_single_of_isFiniteLocallyFree' S₂.X₁ inferInstance
  have hpE : Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace)
      ((DerivedCategory.singleFunctor X.Modules 0).obj S₂.X₂) :=
    AlgebraicGeometry.isPerfect_single_of_isFiniteLocallyFree' S₂.X₂ inferInstance
  have hpW : Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace)
      ((DerivedCategory.singleFunctor X.Modules 0).obj S₃.X₂) :=
    AlgebraicGeometry.isPerfect_single_of_isFiniteLocallyFree' S₃.X₂ inferInstance
  have hpΩ : Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace)
      ((DerivedCategory.singleFunctor X.Modules 0).obj S₁.X₃) :=
    AlgebraicGeometry.isPerfect_obj₃_scheme h₁.singleTriangle
      h₁.singleTriangle_distinguished hpN hpP
  have hpΩ₃ : Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace)
      ((DerivedCategory.singleFunctor X.Modules 0).obj S₃.X₁) :=
    AlgebraicGeometry.isPerfect_single_of_iso e₂.symm hpΩ
  have hcond {E₁ E₂ : DerivedCategory X.Modules} {a : E₁ ⟶ E₂} :
      HasTriangleChernCondition a :=
    Or.inr (Or.inr (Or.inr inferInstance))
  have hdΩ : HasDefinedChernClasses ((DerivedCategory.singleFunctor X.Modules 0).obj S₁.X₃) :=
    (hasDefinedChernClasses_triangle C sX h₁.singleTriangle
      h₁.singleTriangle_distinguished hpN hpP hcond).2.2
  have hdΩ₃ : HasDefinedChernClasses ((DerivedCategory.singleFunctor X.Modules 0).obj S₃.X₁) :=
    (hasDefinedChernClasses_triangle C sX h₃.singleTriangle
      h₃.singleTriangle_distinguished hpΩ₃ hpW hcond).1
  have hS1 : perfectPowerSum C sX hdP p =
      perfectPowerSum C sX hdN p + perfectPowerSum C sX hdΩ p :=
    perfectPowerSum_triangle C sX h₁.singleTriangle h₁.singleTriangle_distinguished
      hpN hpP hcond hdN hdP hdΩ p
  have hS2 : perfectPowerSum C sX hdE p =
      perfectPowerSum C sX hdP₂ p + perfectPowerSum C sX hdO p :=
    perfectPowerSum_triangle C sX h₂.singleTriangle h₂.singleTriangle_distinguished
      hpP₂ hpE hcond hdP₂ hdE hdO p
  have hS3 : perfectPowerSum C sX hdW p =
      perfectPowerSum C sX hdΩ₃ p + perfectPowerSum C sX hQ p :=
    perfectPowerSum_triangle C sX h₃.singleTriangle h₃.singleTriangle_distinguished
      hpΩ₃ hpW hcond hdΩ₃ hdW hQ p
  have htP : perfectPowerSum C sX hdP₂ p = perfectPowerSum C sX hdP p :=
    perfectPowerSum_congr C sX hdP₂ hdP
      ((DerivedCategory.singleFunctor X.Modules 0).mapIso e₁) p
  have htO : perfectPowerSum C sX hdO p = perfectPowerSum C sX hdU p :=
    perfectPowerSum_congr C sX hdO hdU
      ((DerivedCategory.singleFunctor X.Modules 0).mapIso e₃) p
  have htΩ : perfectPowerSum C sX hdΩ₃ p = perfectPowerSum C sX hdΩ p :=
    perfectPowerSum_congr C sX hdΩ₃ hdΩ
      ((DerivedCategory.singleFunctor X.Modules 0).mapIso e₂) p
  have hS1Y : perfectPowerSum C (g ≫ sX) (hdP.derivedPullback g) p =
      perfectPowerSum C (g ≫ sX) (hdN.derivedPullback g) p +
        perfectPowerSum C (g ≫ sX) (hdΩ.derivedPullback g) p := by
    have h := congrArg (TotalChowClass.res g rfl) hS1
    rw [map_add, res_perfectPowerSum_derivedPullback C sX hdP g rfl (hdP.derivedPullback g) p,
      res_perfectPowerSum_derivedPullback C sX hdN g rfl (hdN.derivedPullback g) p,
      res_perfectPowerSum_derivedPullback C sX hdΩ g rfl (hdΩ.derivedPullback g) p] at h
    exact h
  have hS2Y : perfectPowerSum C (g ≫ sX) (hdE.derivedPullback g) p =
      perfectPowerSum C (g ≫ sX) (hdP₂.derivedPullback g) p +
        perfectPowerSum C (g ≫ sX) (hdO.derivedPullback g) p := by
    have h := congrArg (TotalChowClass.res g rfl) hS2
    rw [map_add, res_perfectPowerSum_derivedPullback C sX hdE g rfl (hdE.derivedPullback g) p,
      res_perfectPowerSum_derivedPullback C sX hdP₂ g rfl (hdP₂.derivedPullback g) p,
      res_perfectPowerSum_derivedPullback C sX hdO g rfl (hdO.derivedPullback g) p] at h
    exact h
  have hS3Y : perfectPowerSum C (g ≫ sX) (hdW.derivedPullback g) p =
      perfectPowerSum C (g ≫ sX) (hdΩ₃.derivedPullback g) p +
        perfectPowerSum C (g ≫ sX) (hQ.derivedPullback g) p := by
    have h := congrArg (TotalChowClass.res g rfl) hS3
    rw [map_add, res_perfectPowerSum_derivedPullback C sX hdW g rfl (hdW.derivedPullback g) p,
      res_perfectPowerSum_derivedPullback C sX hdΩ₃ g rfl (hdΩ₃.derivedPullback g) p,
      res_perfectPowerSum_derivedPullback C sX hQ g rfl (hQ.derivedPullback g) p] at h
    exact h
  have htPY : perfectPowerSum C (g ≫ sX) (hdP₂.derivedPullback g) p =
      perfectPowerSum C (g ≫ sX) (hdP.derivedPullback g) p :=
    perfectPowerSum_congr C (g ≫ sX) _ _
      ((Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
        g.toLRSHom.toShHom).mapIso ((DerivedCategory.singleFunctor X.Modules 0).mapIso e₁)) p
  have htΩY : perfectPowerSum C (g ≫ sX) (hdΩ₃.derivedPullback g) p =
      perfectPowerSum C (g ≫ sX) (hdΩ.derivedPullback g) p :=
    perfectPowerSum_congr C (g ≫ sX) _ _
      ((Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
        g.toLRSHom.toShHom).mapIso ((DerivedCategory.singleFunctor X.Modules 0).mapIso e₂)) p
  have hbun (M : X.Modules)
      [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} M]
      [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
        ((Scheme.Modules.pullback g).obj M)]
      (hM : HasDefinedChernClasses ((DerivedCategory.singleFunctor X.Modules 0).obj M)) :
      perfectPowerSum C (g ≫ sX) (hM.derivedPullback g) p =
        powerSumOfFiniteLocallyFree C (g ≫ sX) ((Scheme.Modules.pullback g).obj M) p := by
    calc perfectPowerSum C (g ≫ sX) (hM.derivedPullback g) p
        = TotalChowClass.res g rfl (perfectPowerSum C sX hM p) :=
          (res_perfectPowerSum_derivedPullback C sX hM g rfl (hM.derivedPullback g) p).symm
      _ = TotalChowClass.res g rfl (powerSumOfFiniteLocallyFree C sX M p) := by
          rw [perfectPowerSum_eq_powerSumOfFiniteLocallyFree C sX hM M (Iso.refl _) p]
      _ = powerSumOfFiniteLocallyFree C (g ≫ sX) ((Scheme.Modules.pullback g).obj M) p :=
          res_powerSumOfFiniteLocallyFree C sX M g rfl p
  have hbN := hbun S₁.X₁ hdN
  have hbE := hbun S₂.X₂ hdE
  have hbW := hbun S₃.X₂ hdW
  have hOY : perfectPowerSum C (g ≫ sX) (hdO.derivedPullback g) p =
      powerSumOfFiniteLocallyFree C (g ≫ sX) (SheafOfModules.unit Y.ringCatSheaf) p := by
    calc perfectPowerSum C (g ≫ sX) (hdO.derivedPullback g) p
        = TotalChowClass.res g rfl (perfectPowerSum C sX hdO p) :=
          (res_perfectPowerSum_derivedPullback C sX hdO g rfl (hdO.derivedPullback g) p).symm
      _ = TotalChowClass.res g rfl (perfectPowerSum C sX hdU p) := by rw [htO]
      _ = TotalChowClass.res g rfl
            (powerSumOfFiniteLocallyFree C sX (SheafOfModules.unit X.ringCatSheaf) p) := by
          rw [perfectPowerSum_eq_powerSumOfFiniteLocallyFree C sX hdU _ (Iso.refl _) p]
      _ = powerSumOfFiniteLocallyFree C (g ≫ sX)
            ((Scheme.Modules.pullback g).obj (SheafOfModules.unit X.ringCatSheaf)) p :=
          res_powerSumOfFiniteLocallyFree C sX _ g rfl p
      _ = powerSumOfFiniteLocallyFree C (g ≫ sX) (SheafOfModules.unit Y.ringCatSheaf) p :=
          powerSumOfFiniteLocallyFree_congr C (g ≫ sX) _
            (AlgebraicGeometry.Scheme.Modules.pullbackUnitIso g) p
  have htot : perfectPowerSum C (g ≫ sX) (hQ.derivedPullback g) p =
      perfectPowerSum C (g ≫ sX) (hdW.derivedPullback g) p -
        perfectPowerSum C (g ≫ sX) (hdE.derivedPullback g) p +
        perfectPowerSum C (g ≫ sX) (hdO.derivedPullback g) p +
        perfectPowerSum C (g ≫ sX) (hdN.derivedPullback g) p := by
    have eΩ : perfectPowerSum C (g ≫ sX) (hdΩ.derivedPullback g) p =
        perfectPowerSum C (g ≫ sX) (hdP.derivedPullback g) p -
          perfectPowerSum C (g ≫ sX) (hdN.derivedPullback g) p := by
      rw [hS1Y]; abel
    have eP : perfectPowerSum C (g ≫ sX) (hdP.derivedPullback g) p =
        perfectPowerSum C (g ≫ sX) (hdE.derivedPullback g) p -
          perfectPowerSum C (g ≫ sX) (hdO.derivedPullback g) p := by
      rw [hS2Y, htPY]; abel
    calc perfectPowerSum C (g ≫ sX) (hQ.derivedPullback g) p
        = perfectPowerSum C (g ≫ sX) (hdW.derivedPullback g) p -
            perfectPowerSum C (g ≫ sX) (hdΩ₃.derivedPullback g) p := by
          rw [hS3Y]; abel
      _ = perfectPowerSum C (g ≫ sX) (hdW.derivedPullback g) p -
            perfectPowerSum C (g ≫ sX) (hdΩ.derivedPullback g) p := by rw [htΩY]
      _ = perfectPowerSum C (g ≫ sX) (hdW.derivedPullback g) p -
            (perfectPowerSum C (g ≫ sX) (hdP.derivedPullback g) p -
              perfectPowerSum C (g ≫ sX) (hdN.derivedPullback g) p) := by rw [eΩ]
      _ = perfectPowerSum C (g ≫ sX) (hdW.derivedPullback g) p -
            perfectPowerSum C (g ≫ sX) (hdE.derivedPullback g) p +
            perfectPowerSum C (g ≫ sX) (hdO.derivedPullback g) p +
            perfectPowerSum C (g ≫ sX) (hdN.derivedPullback g) p := by
          rw [eP]; abel
  have hch : perfectChernCharacterComponent C (g ≫ sX) (hQ.derivedPullback g) p =
      chernCharacterOfFiniteLocallyFree C (g ≫ sX) ((Scheme.Modules.pullback g).obj S₃.X₂) p -
        chernCharacterOfFiniteLocallyFree C (g ≫ sX) ((Scheme.Modules.pullback g).obj S₂.X₂) p +
        perfectChernCharacterComponent C (g ≫ sX) (hdO.derivedPullback g) p +
        chernCharacterOfFiniteLocallyFree C (g ≫ sX)
          ((Scheme.Modules.pullback g).obj S₁.X₁) p := by
    have hcomp : (perfectPowerSum C (g ≫ sX) (hQ.derivedPullback g) p) p =
        (perfectPowerSum C (g ≫ sX) (hdW.derivedPullback g) p) p -
          (perfectPowerSum C (g ≫ sX) (hdE.derivedPullback g) p) p +
          (perfectPowerSum C (g ≫ sX) (hdO.derivedPullback g) p) p +
          (perfectPowerSum C (g ≫ sX) (hdN.derivedPullback g) p) p :=
      congrFun htot p
    have eW : ((Nat.factorial p : ℚ)⁻¹) ⊗ₜ[ℤ]
          (perfectPowerSum C (g ≫ sX) (hdW.derivedPullback g) p) p =
        chernCharacterOfFiniteLocallyFree C (g ≫ sX)
          ((Scheme.Modules.pullback g).obj S₃.X₂) p := by
      show ((Nat.factorial p : ℚ)⁻¹) ⊗ₜ[ℤ]
          (perfectPowerSum C (g ≫ sX) (hdW.derivedPullback g) p) p =
        ((Nat.factorial p : ℚ)⁻¹) ⊗ₜ[ℤ]
          (powerSumOfFiniteLocallyFree C (g ≫ sX)
            ((Scheme.Modules.pullback g).obj S₃.X₂) p) p
      rw [hbW]
    have eE : ((Nat.factorial p : ℚ)⁻¹) ⊗ₜ[ℤ]
          (perfectPowerSum C (g ≫ sX) (hdE.derivedPullback g) p) p =
        chernCharacterOfFiniteLocallyFree C (g ≫ sX)
          ((Scheme.Modules.pullback g).obj S₂.X₂) p := by
      show ((Nat.factorial p : ℚ)⁻¹) ⊗ₜ[ℤ]
          (perfectPowerSum C (g ≫ sX) (hdE.derivedPullback g) p) p =
        ((Nat.factorial p : ℚ)⁻¹) ⊗ₜ[ℤ]
          (powerSumOfFiniteLocallyFree C (g ≫ sX)
            ((Scheme.Modules.pullback g).obj S₂.X₂) p) p
      rw [hbE]
    have eN : ((Nat.factorial p : ℚ)⁻¹) ⊗ₜ[ℤ]
          (perfectPowerSum C (g ≫ sX) (hdN.derivedPullback g) p) p =
        chernCharacterOfFiniteLocallyFree C (g ≫ sX)
          ((Scheme.Modules.pullback g).obj S₁.X₁) p := by
      show ((Nat.factorial p : ℚ)⁻¹) ⊗ₜ[ℤ]
          (perfectPowerSum C (g ≫ sX) (hdN.derivedPullback g) p) p =
        ((Nat.factorial p : ℚ)⁻¹) ⊗ₜ[ℤ]
          (powerSumOfFiniteLocallyFree C (g ≫ sX)
            ((Scheme.Modules.pullback g).obj S₁.X₁) p) p
      rw [hbN]
    calc perfectChernCharacterComponent C (g ≫ sX) (hQ.derivedPullback g) p
        = ((Nat.factorial p : ℚ)⁻¹) ⊗ₜ[ℤ]
            (perfectPowerSum C (g ≫ sX) (hQ.derivedPullback g) p) p := rfl
      _ = ((Nat.factorial p : ℚ)⁻¹) ⊗ₜ[ℤ]
            ((perfectPowerSum C (g ≫ sX) (hdW.derivedPullback g) p) p -
              (perfectPowerSum C (g ≫ sX) (hdE.derivedPullback g) p) p +
              (perfectPowerSum C (g ≫ sX) (hdO.derivedPullback g) p) p +
              (perfectPowerSum C (g ≫ sX) (hdN.derivedPullback g) p) p) := by
          rw [hcomp]
      _ = chernCharacterOfFiniteLocallyFree C (g ≫ sX)
              ((Scheme.Modules.pullback g).obj S₃.X₂) p -
            chernCharacterOfFiniteLocallyFree C (g ≫ sX)
              ((Scheme.Modules.pullback g).obj S₂.X₂) p +
            perfectChernCharacterComponent C (g ≫ sX) (hdO.derivedPullback g) p +
            chernCharacterOfFiniteLocallyFree C (g ≫ sX)
              ((Scheme.Modules.pullback g).obj S₁.X₁) p := by
          rw [TensorProduct.tmul_add, TensorProduct.tmul_add, TensorProduct.tmul_sub,
            eW, eE, eN]
          rfl
  have hcapO : rationalChowCap C (gysinSystemOfInvertible C) (g ≫ sX) (p : ℤ)
      (perfectChernCharacterComponent C (g ≫ sX) (hdO.derivedPullback g) p) =
      (if p = 0 then 1 else 0) := by
    by_cases hp : p = 0
    · subst hp
      rw [if_pos rfl]
      haveI : AlgebraicGeometry.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property
          (SheafOfModules.unit Y.ringCatSheaf) :=
        AlgebraicGeometry.SheafOfModules.isInvertible_unit Y.presheaf Y.ringCatSheaf.property
      letI := isFiniteLocallyFreeOfRank_one_of_isInvertible (SheafOfModules.unit Y.ringCatSheaf)
      have hrank : perfectRankClass C (g ≫ sX) (hdO.derivedPullback g) = 1 := by
        calc perfectRankClass C (g ≫ sX) (hdO.derivedPullback g)
            = perfectPowerSum C (g ≫ sX) (hdO.derivedPullback g) 0 :=
              (perfectPowerSum_zero_and_perfectChernCharacterComponent_zero C (g ≫ sX)
                (hdO.derivedPullback g)).1.symm
          _ = powerSumOfFiniteLocallyFree C (g ≫ sX) (SheafOfModules.unit Y.ringCatSheaf) 0 := by
              rw [hOY]
          _ = powerSumTotal C (g ≫ sX) (SheafOfModules.unit Y.ringCatSheaf) 1 0 :=
              powerSumOfFiniteLocallyFree_eq_powerSumTotal C (g ≫ sX) _ 1 0
          _ = ((1 : ℕ) : TotalChowClass C (g ≫ sX)) := powerSumTotal_zero C (g ≫ sX) _ 1
          _ = 1 := Nat.cast_one
      rw [(perfectPowerSum_zero_and_perfectChernCharacterComponent_zero C (g ≫ sX)
        (hdO.derivedPullback g)).2, hrank]
      exact Stacks.WeilDeRham.rationalChowCap_one_zero C (g ≫ sX)
    · rw [if_neg hp]
      haveI : AlgebraicGeometry.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property
          (SheafOfModules.unit Y.ringCatSheaf) :=
        AlgebraicGeometry.SheafOfModules.isInvertible_unit Y.presheaf Y.ringCatSheaf.property
      letI := isFiniteLocallyFreeOfRank_one_of_isInvertible (SheafOfModules.unit Y.ringCatSheaf)
      have hdUY : HasDefinedChernClasses
          ((DerivedCategory.singleFunctor Y.Modules 0).obj (SheafOfModules.unit Y.ringCatSheaf)) :=
        ⟨singleFunctorPresentation _⟩
      have hchern : perfectChernClass C (g ≫ sX) hdUY = 1 := by
        calc perfectChernClass C (g ≫ sX) hdUY
            = perfectChernClass C (g ≫ sX) (hasDefinedChernClasses_singleZero
                (SheafOfModules.unit Y.ringCatSheaf) 1) :=
              perfectChernClass_congr C (g ≫ sX) hdUY _ (Iso.refl _)
          _ = totalChern C (g ≫ sX) (SheafOfModules.unit Y.ringCatSheaf) 1 :=
              perfectChernClass_singleZero C (g ≫ sX) _ 1
          _ = 1 := totalChern_unit C (g ≫ sX)
      have hP0 : perfectPowerSum C (g ≫ sX) (hdO.derivedPullback g) p = 0 := by
        calc perfectPowerSum C (g ≫ sX) (hdO.derivedPullback g) p
            = powerSumOfFiniteLocallyFree C (g ≫ sX)
                (SheafOfModules.unit Y.ringCatSheaf) p := hOY
          _ = perfectPowerSum C (g ≫ sX) hdUY p :=
              (perfectPowerSum_eq_powerSumOfFiniteLocallyFree C (g ≫ sX) hdUY _
                (Iso.refl _) p).symm
          _ = 0 := by
              obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
              rw [perfectPowerSum, hchern]
              simp [AlgebraicGeometry.newtonPowerSum_succ, TotalChowClass.homComponent_one]
      have hcomp0 : (perfectPowerSum C (g ≫ sX) (hdO.derivedPullback g) p) p = 0 :=
        congrFun hP0 p
      show rationalChowCap C (gysinSystemOfInvertible C) (g ≫ sX) (p : ℤ)
          (((Nat.factorial p : ℚ)⁻¹) ⊗ₜ[ℤ]
            (perfectPowerSum C (g ≫ sX) (hdO.derivedPullback g) p) p) = 0
      rw [hcomp0, TensorProduct.tmul_zero, map_zero]
  calc rationalChowCap C (gysinSystemOfInvertible C) (g ≫ sX) p
        (perfectChernCharacterComponent C (g ≫ sX) (hQ.derivedPullback g) p)
      = rationalChowCap C (gysinSystemOfInvertible C) (g ≫ sX) (p : ℤ)
          (chernCharacterOfFiniteLocallyFree C (g ≫ sX)
              ((Scheme.Modules.pullback g).obj S₃.X₂) p -
            chernCharacterOfFiniteLocallyFree C (g ≫ sX)
              ((Scheme.Modules.pullback g).obj S₂.X₂) p +
            perfectChernCharacterComponent C (g ≫ sX) (hdO.derivedPullback g) p +
            chernCharacterOfFiniteLocallyFree C (g ≫ sX)
              ((Scheme.Modules.pullback g).obj S₁.X₁) p) := by
        rw [hch]
    _ = rationalChowCap C (gysinSystemOfInvertible C) (g ≫ sX) (p : ℤ)
            (chernCharacterOfFiniteLocallyFree C (g ≫ sX)
              ((Scheme.Modules.pullback g).obj S₃.X₂) p) -
          rationalChowCap C (gysinSystemOfInvertible C) (g ≫ sX) (p : ℤ)
            (chernCharacterOfFiniteLocallyFree C (g ≫ sX)
              ((Scheme.Modules.pullback g).obj S₂.X₂) p) +
          rationalChowCap C (gysinSystemOfInvertible C) (g ≫ sX) (p : ℤ)
            (perfectChernCharacterComponent C (g ≫ sX) (hdO.derivedPullback g) p) +
          rationalChowCap C (gysinSystemOfInvertible C) (g ≫ sX) (p : ℤ)
            (chernCharacterOfFiniteLocallyFree C (g ≫ sX)
              ((Scheme.Modules.pullback g).obj S₁.X₁) p) := by
        rw [map_add, map_add, map_sub]
    _ = rationalChowCap C (gysinSystemOfInvertible C) (g ≫ sX) (p : ℤ)
            (chernCharacterOfFiniteLocallyFree C (g ≫ sX)
              ((Scheme.Modules.pullback g).obj S₃.X₂) p) -
          rationalChowCap C (gysinSystemOfInvertible C) (g ≫ sX) (p : ℤ)
            (chernCharacterOfFiniteLocallyFree C (g ≫ sX)
              ((Scheme.Modules.pullback g).obj S₂.X₂) p) +
          (if p = 0 then 1 else 0) +
          rationalChowCap C (gysinSystemOfInvertible C) (g ≫ sX) (p : ℤ)
            (chernCharacterOfFiniteLocallyFree C (g ≫ sX)
              ((Scheme.Modules.pullback g).obj S₁.X₁) p) := by
        rw [hcapO]

end HodgeAtoms.SchemeGRR
