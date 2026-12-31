module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.DerivedVarieties.FourierMukai.DiagonalKernelPerfect
public import StacksFrontier.AlgebraicGeometry.Duality.CompactlySupportedCohomology.CompactificationShriek
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.PerfectMorphism.MayerVietorisTorDimension
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.PerfectMorphism.RegularImmersion
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularImmersion.Implications
public import StacksFrontier.AlgebraicGeometry.Chow.AdamsOperator.WholeSchemeChernMaps
public import StacksFrontier.AlgebraicGeometry.Perfect.BoundedLocallyFreeComplexes.QcohPresentation
public import StacksFrontier.AlgebraicGeometry.Chow.BabyLocalizedChern.LocalizedPowerSumAtInfinity
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.DerivedChernClasses
public import StacksFrontier.AlgebraicGeometry.RegularSequence.ExtVanishingImmersion
public import StacksFrontier.AlgebraicGeometry.UnboundedDerivedDirectImage.QuasiCoherence
public import StacksFrontier.AlgebraicGeometry.RegularImmersion.CodimLocal

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry Stacks.AlgebraicGeometry.RegularIdealSheaf

universe u

namespace HodgeAtoms.SchemeGRR

attribute [local instance 10000] HasDerivedCategory.standard

/-- The Chern character component `ch_p` of a perfect complex depends only on its
isomorphism class: for `E ≅ E'` with defined Chern classes, the components agree. -/
theorem perfectChernCharacterComponent_congr_of_iso (C : ChowSituation.{u})
    {X : Scheme.{u}} (sX : X ⟶ C.S) [LocallyOfFiniteType sX]
    {E E' : DerivedCategory X.Modules}
    (hE : HasDefinedChernClasses E) (hE' : HasDefinedChernClasses E') (e : E ≅ E') (p : ℕ) :
    perfectChernCharacterComponent C sX hE p =
      perfectChernCharacterComponent C sX hE' p := by
  rw [perfectChernCharacterComponent, perfectChernCharacterComponent,
    perfectPowerSumComponent_congr C sX hE hE' e p]

/-- Derived pushforward along a regular closed immersion of codimension `r` of a finite
locally free module in degree zero is perfect. -/
theorem isPerfect_derivedPushforwardModules_single_of_isRegularClosedImmersionOfCodim
    {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] {r : ℕ}
    (hreg : IsRegularClosedImmersionOfCodim i r)
    (G : Z.Modules) [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} G]
    [IsNoetherian X] :
    Stacks.Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace)
      ((derivedPushforwardModules i).obj
        ((DerivedCategory.singleFunctor Z.Modules 0).obj G)) := by
  have hperf : Perfect i := perfect_of_isKoszulRegularImmersion i
    (isKoszulRegularImmersion_of_isRegularImmersion i
      (IsRegularClosedImmersionOfCodim.isRegularImmersion i hreg))
  exact @PerfectProperDirectImage.isPerfect_derivedPushforward_of_isPerfect _ _ i _ hperf _
    _ (isPerfect_singleFunctor_standard Z G inferInstance)

/-- The (underived) pushforward along a regular closed immersion of codimension `r` of a
finite locally free module, in degree zero, is perfect. -/
theorem isPerfect_single_pushforward_of_isRegularClosedImmersionOfCodim
    {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] {r : ℕ}
    (hreg : IsRegularClosedImmersionOfCodim i r)
    (G : Z.Modules) [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} G]
    [IsNoetherian X] :
    Stacks.Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace)
      ((DerivedCategory.singleFunctor X.Modules 0).obj
        ((Scheme.Modules.pushforward i).obj G)) :=
  Perfect.BoundedLocallyFreeComplexes.isPerfect_of_iso (derivedPushforwardSingleIso i G)
    (isPerfect_derivedPushforwardModules_single_of_isRegularClosedImmersionOfCodim
      i hreg G)

/-- For `i ≫ π = q`, the derived pushforward along `q` of a module in degree zero is
isomorphic to the derived pushforward along `π` of the derived pushforward along `i`. -/
theorem nonempty_derivedPushforwardModules_comp_single_iso
    {X P T : Scheme.{u}} (i : X ⟶ P) (π : P ⟶ T) [QuasiCompact i] [QuasiSeparated i]
    [QuasiCompact π] [QuasiSeparated π] (q : X ⟶ T) (hi : i ≫ π = q) (G : X.Modules) :
    Nonempty (((derivedPushforwardModules π).obj
        ((derivedPushforwardModules i).obj
          ((DerivedCategory.singleFunctor X.Modules 0).obj G))) ≅
      ((derivedPushforwardModules q).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj G))) :=
  ⟨(derivedPushforwardModulesCompIso i π).app _ ≪≫
    eqToIso (congrArg (fun f => (derivedPushforwardModules f).obj
      ((DerivedCategory.singleFunctor X.Modules 0).obj G)) hi)⟩

end HodgeAtoms.SchemeGRR
