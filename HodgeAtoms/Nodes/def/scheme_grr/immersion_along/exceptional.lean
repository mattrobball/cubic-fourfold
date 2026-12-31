module

public import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.RegularImmersionDeformationChernQ
import HodgeAtoms.Nodes.«def».scheme_grr.immersion_along.tor_bundle

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open Stacks.ProjectiveCompletion Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces

universe u
namespace HodgeAtoms.SchemeGRR
attribute [local instance 10000] HasDerivedCategory.standard

/-- The exceptional restriction of the deformation of a finite locally free bundle: for
`i : Z ⟶ X` a regular closed immersion and `G` a finite locally free module on `Z`, the
derived pullback of the deformation `Q_G` (the pushforward of `G` from the relative line,
pulled back to it along the projection to `Z`) to the exceptional fibre is the pushforward
of `G` along the zero section of the projective completion, pulled back along
`zeroSection ≫ proj`. This is the bundle form of
`Stacks.Chow.derivedPullbackExceptionalFibreZeroSectionIso`. -/
theorem exceptionalBundleIso {X S Z : Scheme.{u}} (f : X ⟶ S) (i : Z ⟶ X)
    [IsClosedImmersion i] [IsLocallyNoetherian Z] (hi : IsRegularImmersion i) (r : ℕ)
    [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      (conormalModule i) r] [IsIso i.toImage]
    (G : Z.Modules) [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} G] :
    Nonempty
      ((derivedPullback
          (pullback.fst (modificationProjectionAtInfinity f
            (blowupAtInfinityToProjectiveLineProduct i.ker f)) i ≫
              modificationInclusionAtInfinity f
                (blowupAtInfinityToProjectiveLineProduct i.ker f)).toLRSHom.toShHom).obj
          ((DerivedCategory.singleFunctor (blowupAtInfinity i.ker).Modules 0).obj
            ((Scheme.Modules.pushforward (lineToBlowupAtInfinity i.ker)).obj
              ((Scheme.Modules.pullback
                ((relativeProjectiveLine i.ker.subscheme ↘ i.ker.subscheme) ≫
                  inv i.toImage)).obj G))) ≅
        (derivedPullback
          (exceptionalFibreIsoProjectiveCompletion f i hi).hom.toLRSHom.toShHom).obj
          ((DerivedCategory.singleFunctor
              (projectiveCompletion
                (dualSheaf (VirtualNormalBundle.ofIsRegularImmersion i hi).bundle)).Modules 0).obj
            ((Scheme.Modules.pushforward
              (zeroSection (dualSheaf (VirtualNormalBundle.ofIsRegularImmersion i hi).bundle))).obj
              ((Scheme.Modules.pullback
                (zeroSection (dualSheaf (VirtualNormalBundle.ofIsRegularImmersion i hi).bundle) ≫
                  projectiveCompletionProj
                    (dualSheaf (VirtualNormalBundle.ofIsRegularImmersion i hi).bundle))).obj G)))) := by
  haveI : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.pullback
        ((relativeProjectiveLine i.ker.subscheme ↘ i.ker.subscheme) ≫
          inv i.toImage)).obj G) :=
    Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.pullback_scheme _ _ inferInstance
  haveI : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.pullback
        (zeroSection (dualSheaf (VirtualNormalBundle.ofIsRegularImmersion i hi).bundle) ≫
          projectiveCompletionProj
            (dualSheaf (VirtualNormalBundle.ofIsRegularImmersion i hi).bundle))).obj G) :=
    Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.pullback_scheme _ _ inferInstance
  -- The vertex square, as in `derivedPullbackExceptionalFibreLineIso`.
  obtain ⟨e1⟩ := torIndependentBundleIso
    (isPullback_vertex_lineToBlowupAtInfinity f i)
    (torIndependent_lineToBlowupAtInfinity_exceptionalFibre f i)
    ((Scheme.Modules.pullback
      ((relativeProjectiveLine i.ker.subscheme ↘ i.ker.subscheme) ≫
        inv i.toImage)).obj G)
  -- The composite `Z ⟶ ℙ¹_Z ⟶ Z` of the vertex map and the line pullback map is the identity.
  have h1comp : (i.toImage ≫ lineInfinitySection i.ker.subscheme) ≫
      ((relativeProjectiveLine i.ker.subscheme ↘ i.ker.subscheme) ≫ inv i.toImage) = 𝟙 Z :=
    calc (i.toImage ≫ lineInfinitySection i.ker.subscheme) ≫
          ((relativeProjectiveLine i.ker.subscheme ↘ i.ker.subscheme) ≫ inv i.toImage)
        = i.toImage ≫ (lineInfinitySection i.ker.subscheme ≫
            ((relativeProjectiveLine i.ker.subscheme ↘ i.ker.subscheme) ≫ inv i.toImage)) :=
          Category.assoc _ _ _
      _ = i.toImage ≫ ((lineInfinitySection i.ker.subscheme ≫
            (relativeProjectiveLine i.ker.subscheme ↘ i.ker.subscheme)) ≫ inv i.toImage) :=
          congrArg (i.toImage ≫ ·) (Category.assoc _ _ _).symm
      _ = i.toImage ≫ (𝟙 i.ker.subscheme ≫ inv i.toImage) :=
          congrArg (i.toImage ≫ ·)
            (congrArg (· ≫ inv i.toImage) (lineInfinitySection_comp i.ker.subscheme))
      _ = i.toImage ≫ inv i.toImage :=
          congrArg (i.toImage ≫ ·) (Category.id_comp _)
      _ = 𝟙 Z := IsIso.hom_inv_id i.toImage
  have iso1 : ((Scheme.Modules.pullback
        (i.toImage ≫ lineInfinitySection i.ker.subscheme)).obj
      ((Scheme.Modules.pullback
        ((relativeProjectiveLine i.ker.subscheme ↘ i.ker.subscheme) ≫
          inv i.toImage)).obj G)) ≅ G :=
    (Scheme.Modules.pullbackComp (i.toImage ≫ lineInfinitySection i.ker.subscheme)
      ((relativeProjectiveLine i.ker.subscheme ↘ i.ker.subscheme) ≫ inv i.toImage)).app G ≪≫
      (Scheme.Modules.pullbackCongr h1comp).app G ≪≫
      (Scheme.Modules.pullbackId Z).app G
  -- The zero-section square, copied from `derivedPullbackExceptionalFibreZeroSectionIso`.
  let hker := ker_vertex_comp_exceptionalDivisorIsoProjectiveCompletion_hom i hi r
  let θ := Stacks.AlgebraicGeometry.KerChart.isoOfKerEq _ _ hker
  have hθ := Stacks.AlgebraicGeometry.KerChart.isoOfKerEq_hom_comp _ _ hker
  have sq : IsPullback ((normalConeZeroSection i ≫ normalConeToExceptionalDivisor i) ≫
        (isPullback_exceptionalDivisorToFibreAtInfinity f i).isoPullback.hom) θ.inv
      (exceptionalFibreIsoProjectiveCompletion f i hi).hom
      (zeroSection (dualSheaf (VirtualNormalBundle.ofIsRegularImmersion i hi).bundle)) := by
    refine IsPullback.of_vert_isIso ⟨?_⟩
    rw [← hθ, Iso.inv_hom_id_assoc]
    simp only [exceptionalFibreIsoProjectiveCompletion, Iso.trans_hom, Iso.symm_hom,
      Category.assoc, Iso.hom_inv_id_assoc]
  obtain ⟨e2⟩ := torIndependentBundleIso sq
    (AlgebraicGeometry.torIndependent_of_flat_right _ _)
    ((Scheme.Modules.pullback
      (zeroSection (dualSheaf (VirtualNormalBundle.ofIsRegularImmersion i hi).bundle) ≫
        projectiveCompletionProj
          (dualSheaf (VirtualNormalBundle.ofIsRegularImmersion i hi).bundle))).obj G)
  -- The composite `Z ⟶ 𝐏(𝒪_Z) ⟶ Z` of `θ⁻¹` and `zeroSection ≫ proj` is the identity.
  have h2comp : θ.inv ≫
      (zeroSection (dualSheaf (VirtualNormalBundle.ofIsRegularImmersion i hi).bundle) ≫
        projectiveCompletionProj
          (dualSheaf (VirtualNormalBundle.ofIsRegularImmersion i hi).bundle)) = 𝟙 Z :=
    calc θ.inv ≫ (zeroSection (dualSheaf (VirtualNormalBundle.ofIsRegularImmersion i hi).bundle) ≫
          projectiveCompletionProj
            (dualSheaf (VirtualNormalBundle.ofIsRegularImmersion i hi).bundle))
        = (θ.inv ≫ zeroSection (dualSheaf (VirtualNormalBundle.ofIsRegularImmersion i hi).bundle)) ≫
            projectiveCompletionProj
              (dualSheaf (VirtualNormalBundle.ofIsRegularImmersion i hi).bundle) :=
          (Category.assoc _ _ _).symm
      _ = (((normalConeZeroSection i ≫ normalConeToExceptionalDivisor i) ≫
              (isPullback_exceptionalDivisorToFibreAtInfinity f i).isoPullback.hom) ≫
            (exceptionalFibreIsoProjectiveCompletion f i hi).hom) ≫
            projectiveCompletionProj
              (dualSheaf (VirtualNormalBundle.ofIsRegularImmersion i hi).bundle) :=
          congrArg (· ≫ projectiveCompletionProj
            (dualSheaf (VirtualNormalBundle.ofIsRegularImmersion i hi).bundle)) sq.w.symm
      _ = ((normalConeZeroSection i ≫ normalConeToExceptionalDivisor i) ≫
              (isPullback_exceptionalDivisorToFibreAtInfinity f i).isoPullback.hom) ≫
            ((exceptionalFibreIsoProjectiveCompletion f i hi).hom ≫
              projectiveCompletionProj
                (dualSheaf (VirtualNormalBundle.ofIsRegularImmersion i hi).bundle)) :=
          Category.assoc _ _ _
      _ = ((normalConeZeroSection i ≫ normalConeToExceptionalDivisor i) ≫
              (isPullback_exceptionalDivisorToFibreAtInfinity f i).isoPullback.hom) ≫
            pullback.snd (modificationProjectionAtInfinity f
              (blowupAtInfinityToProjectiveLineProduct i.ker f)) i :=
          congrArg _ (exceptionalFibreIsoProjectiveCompletion_hom_projection f i hi)
      _ = (normalConeZeroSection i ≫ normalConeToExceptionalDivisor i) ≫
            ((isPullback_exceptionalDivisorToFibreAtInfinity f i).isoPullback.hom ≫
              pullback.snd (modificationProjectionAtInfinity f
                (blowupAtInfinityToProjectiveLineProduct i.ker f)) i) :=
          Category.assoc _ _ _
      _ = (normalConeZeroSection i ≫ normalConeToExceptionalDivisor i) ≫
            exceptionalDivisorToCentre i :=
          congrArg _ (IsPullback.isoPullback_hom_snd
            (isPullback_exceptionalDivisorToFibreAtInfinity f i))
      _ = 𝟙 Z := vertex_comp_exceptionalDivisorToCentre i
  have iso2 : ((Scheme.Modules.pullback θ.inv).obj
      ((Scheme.Modules.pullback
        (zeroSection (dualSheaf (VirtualNormalBundle.ofIsRegularImmersion i hi).bundle) ≫
          projectiveCompletionProj
            (dualSheaf (VirtualNormalBundle.ofIsRegularImmersion i hi).bundle))).obj G)) ≅ G :=
    (Scheme.Modules.pullbackComp θ.inv
      (zeroSection (dualSheaf (VirtualNormalBundle.ofIsRegularImmersion i hi).bundle) ≫
        projectiveCompletionProj
          (dualSheaf (VirtualNormalBundle.ofIsRegularImmersion i hi).bundle))).app G ≪≫
      (Scheme.Modules.pullbackCongr h2comp).app G ≪≫
      (Scheme.Modules.pullbackId Z).app G
  exact ⟨e1 ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso
      ((Scheme.Modules.pushforward
        ((normalConeZeroSection i ≫ normalConeToExceptionalDivisor i) ≫
          (isPullback_exceptionalDivisorToFibreAtInfinity f i).isoPullback.hom)).mapIso iso1) ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso
      ((Scheme.Modules.pushforward
        ((normalConeZeroSection i ≫ normalConeToExceptionalDivisor i) ≫
          (isPullback_exceptionalDivisorToFibreAtInfinity f i).isoPullback.hom)).mapIso iso2.symm) ≪≫
    e2.symm⟩

end HodgeAtoms.SchemeGRR
