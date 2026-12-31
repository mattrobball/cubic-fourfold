module

public import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.RegularImmersionDeformationChernQ
import StacksFrontier.AlgebraicGeometry.Chow.InfinityCentreLineRegular
import HodgeAtoms.Nodes.«def».scheme_grr.immersion_along.affine
import HodgeAtoms.Nodes.«def».scheme_grr.immersion_along.chart_zero
import HodgeAtoms.Nodes.«def».scheme_grr.immersion_along.defined
import HodgeAtoms.Nodes.«def».scheme_grr.immersion_along.defined_iso
import HodgeAtoms.Nodes.«def».scheme_grr.immersion_along.disjoint
import HodgeAtoms.Nodes.«def».scheme_grr.immersion_along.exceptional
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open Stacks.ProjectiveCompletion Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces

universe u
namespace HodgeAtoms.SchemeGRR
attribute [local instance 10000] HasDerivedCategory.standard

/-- A deformation of the pushforward bundle, with its restrictions on the three pieces. -/
theorem bundleDeformation (C : ChowSituation.{u}) {Z X : Scheme.{u}} (sX : X ⟶ C.S)
    [LocallyOfFiniteType sX] [CompactSpace X] (i : Z ⟶ X) [IsClosedImmersion i] {r : ℕ}
    (hreg : IsRegularClosedImmersionOfCodim i r)
    (G : Z.Modules) [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} G] :
    letI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (i ≫ sX)
    letI := hreg.isFiniteLocallyFreeOfRank_conormalModule
    let B := dualSheaf (VirtualNormalBundle.ofIsRegularImmersion i hreg.isRegularImmersion).bundle
    let b := blowupAtInfinityToProjectiveLineProduct i.ker sX
    let hA := isIso_pullback_snd_blowupAtInfinityToProjectiveLineProduct i.ker sX
    let πInf := modificationProjectionAtInfinity sX b
    let ιInf := modificationInclusionAtInfinity sX b
    let t := strictTransformToFibreAtInfinity sX i
    let φ := (exceptionalFibreIsoProjectiveCompletion sX i hreg.isRegularImmersion).hom
    ∃ (Q : DerivedCategory (blowupAtInfinity i.ker).Modules)
      (_ : HasDefinedChernClasses Q) (_ : HasDefinedChernClasses ((DerivedCategory.singleFunctor (projectiveCompletion B).Modules 0).obj
      ((Scheme.Modules.pushforward (Stacks.ProjectiveCompletion.zeroSection B)).obj
        ((Scheme.Modules.pullback (Stacks.ProjectiveCompletion.zeroSection B ≫ projectiveCompletionProj B)).obj G)))),
      IsZero ((derivedPullback (t ≫ ιInf).toLRSHom.toShHom).obj Q) ∧
      Nonempty ((derivedPullback (modificationSectionAtZero sX b
        (isIso_modificationFibreAtZeroProjection sX b hA)).toLRSHom.toShHom).obj Q ≅
        ((DerivedCategory.singleFunctor X.Modules 0).obj
      ((Scheme.Modules.pushforward i).obj G))) ∧
      Nonempty ((derivedPullback (pullback.fst πInf i ≫ ιInf).toLRSHom.toShHom).obj Q ≅
        (derivedPullback φ.toLRSHom.toShHom).obj ((DerivedCategory.singleFunctor (projectiveCompletion B).Modules 0).obj
      ((Scheme.Modules.pushforward (Stacks.ProjectiveCompletion.zeroSection B)).obj
        ((Scheme.Modules.pullback (Stacks.ProjectiveCompletion.zeroSection B ≫ projectiveCompletionProj B)).obj G)))) := by
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  haveI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (i ≫ sX)
  haveI : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.pullback
        ((relativeProjectiveLine i.ker.subscheme ↘ i.ker.subscheme) ≫ inv i.toImage)).obj G) :=
    Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.pullback_scheme _ _ inferInstance
  haveI : AlgebraicGeometry.Perfect (lineToBlowupAtInfinity i.ker) :=
    perfect_lineToBlowupAtInfinity i hreg
  haveI : CompactSpace (blowupAtInfinity i.ker) :=
    Stacks.AlgebraicGeometry.compactSpace_of_isProper (blowupAtInfinityToBase i.ker)
  have hQ : HasDefinedChernClasses
      ((DerivedCategory.singleFunctor (blowupAtInfinity i.ker).Modules 0).obj
        ((Scheme.Modules.pushforward (lineToBlowupAtInfinity i.ker)).obj
          ((Scheme.Modules.pullback
            ((relativeProjectiveLine i.ker.subscheme ↘ i.ker.subscheme) ≫ inv i.toImage)).obj G))) :=
    pushforwardBundleDefined C (blowupAtInfinityToBase i.ker ≫ sX) (lineToBlowupAtInfinity i.ker)
      ((Scheme.Modules.pullback
        ((relativeProjectiveLine i.ker.subscheme ↘ i.ker.subscheme) ≫ inv i.toImage)).obj G)
  have hk : Disjoint
      (Set.range (strictTransformToFibreAtInfinity sX i ≫
        modificationInclusionAtInfinity sX
          (blowupAtInfinityToProjectiveLineProduct i.ker sX)).base)
      (Set.range (lineToBlowupAtInfinity i.ker).base) := by
    rw [strictTransformToFibreAtInfinity_inclusion, Scheme.IdealSheafData.range_subschemeι,
      Set.disjoint_iff]
    rintro _ ⟨hx, y, rfl⟩
    have hy : y ∈ ((strictTransformIdealAtInfinity i.ker).comap
        (lineToBlowupAtInfinity i.ker)).support := by
      rwa [Scheme.IdealSheafData.support_comap]
    rwa [congrArg Scheme.IdealSheafData.support
      (comap_strictTransformIdealAtInfinity_lineToBlowupAtInfinity i.ker)] at hy
  have hz : IsZero ((derivedPullback
      (strictTransformToFibreAtInfinity sX i ≫
        modificationInclusionAtInfinity sX
          (blowupAtInfinityToProjectiveLineProduct i.ker sX)).toLRSHom.toShHom).obj
      ((DerivedCategory.singleFunctor (blowupAtInfinity i.ker).Modules 0).obj
        ((Scheme.Modules.pushforward (lineToBlowupAtInfinity i.ker)).obj
          ((Scheme.Modules.pullback
            ((relativeProjectiveLine i.ker.subscheme ↘ i.ker.subscheme) ≫ inv i.toImage)).obj G)))) :=
    disjointBundleZero (lineToBlowupAtInfinity i.ker) _ _ hk
  have he0 := sectionZeroChartIso sX (blowupAtInfinityToProjectiveLineProduct i.ker sX)
    (isIso_pullback_snd_blowupAtInfinityToProjectiveLineProduct i.ker sX)
    ((DerivedCategory.singleFunctor (blowupAtInfinity i.ker).Modules 0).obj
      ((Scheme.Modules.pushforward (lineToBlowupAtInfinity i.ker)).obj
        ((Scheme.Modules.pullback
          ((relativeProjectiveLine i.ker.subscheme ↘ i.ker.subscheme) ≫ inv i.toImage)).obj G)))
    ((DerivedCategory.singleFunctor X.Modules 0).obj ((Scheme.Modules.pushforward i).obj G))
    (affineChartBundleIso sX i G)
  haveI : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      (conormalModule i) r := hreg.isFiniteLocallyFreeOfRank_conormalModule
  obtain ⟨ψ⟩ := exceptionalBundleIso sX i hreg.isRegularImmersion r G
  have hF : HasDefinedChernClasses
      ((DerivedCategory.singleFunctor
        (projectiveCompletion
          (dualSheaf (VirtualNormalBundle.ofIsRegularImmersion i hreg.isRegularImmersion).bundle)).Modules 0).obj
        ((Scheme.Modules.pushforward
          (Stacks.ProjectiveCompletion.zeroSection
            (dualSheaf (VirtualNormalBundle.ofIsRegularImmersion i hreg.isRegularImmersion).bundle))).obj
          ((Scheme.Modules.pullback
            (Stacks.ProjectiveCompletion.zeroSection
              (dualSheaf (VirtualNormalBundle.ofIsRegularImmersion i hreg.isRegularImmersion).bundle) ≫
            projectiveCompletionProj
              (dualSheaf (VirtualNormalBundle.ofIsRegularImmersion i hreg.isRegularImmersion).bundle))).obj G))) :=
    definedOfPullIso (exceptionalFibreIsoProjectiveCompletion sX i hreg.isRegularImmersion).hom _
      (hasDefinedChernClasses_of_iso (hQ.derivedPullback _) ψ)
  refine ⟨((DerivedCategory.singleFunctor (blowupAtInfinity i.ker).Modules 0).obj
      ((Scheme.Modules.pushforward (lineToBlowupAtInfinity i.ker)).obj
        ((Scheme.Modules.pullback
          ((relativeProjectiveLine i.ker.subscheme ↘ i.ker.subscheme) ≫ inv i.toImage)).obj G))),
    hQ, hF, hz, he0, ⟨ψ⟩⟩

end HodgeAtoms.SchemeGRR
