module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.DimensionClassCodimension
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.CodimensionGysinFunctoriality
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme_hom
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scheme_gysin.chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scheme_gysin.cap_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scheme_gysin.cap_zero
import HodgeAtoms.Nodes.«def».chow.deformation_specialization.api

public section

open CategoryTheory AlgebraicGeometry
open Stacks.WeilCohomology
open HodgeAtoms.Chow.StacksHomotopyBridge
open scoped TensorProduct

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "C₀" => Stacks.Chow.fieldChowSituation ℂ
local notation "G₀" => fieldGysinSystem ℂ

open Stack TauCeti.AlgebraicGeometry

/-- On the special fibre of the matching deformation, the specialization
of the ambient cap is the flat pullback of the restricted cap. -/
theorem bigJFixed_gysin_cap_fibre (X X' : Over S)
    [AlgebraicGeometry.IsIntegral X.left] [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [LocallyOfFiniteType (X.left ↘ S)]
    [AlgebraicGeometry.IsIntegral X'.left] [IsLocallyNoetherian X'.left] [IsProjective X'.hom]
    [LocallyOfFiniteType (X'.left ↘ S)]
    (m m' : ℕ) [SmoothOfRelativeDimension m X.hom] [SmoothOfRelativeDimension m' X'.hom]
    [Smooth X.hom] [Smooth X'.hom] (f : X ⟶ X') [LocallyOfFiniteType f.left]
    (c k k' : ℕ) (h : 2 * c + 2 * k = 2 * m) (h' : 2 * c + 2 * k' = 2 * m')
    (d : ℕ) (hd : m + d = m')
    (hX : IsSeparatedDMFiniteType (schemeOverStack X))
    (hY : IsSeparatedDMFiniteType (schemeOverStack X'))
    (i : StackOver.Hom (schemeOverStack X) (schemeOverStack X'))
    (hi : i.left = schemeStackMap f.left)
    (α : Stacks.Chow.chowCohomologyComponent C₀ G₀ X'.hom c) :
    let t : StackOver.Hom (schemeOverStack X') (schemeOverStack X') := 𝟙 (schemeOverStack X').toOver
    let _W := StackOver.twoFibreProduct t i
    let hW := twoFibreProduct_dmFiniteType hX hY hY i t
    let eX := (chowGroupSchemeStackHom ℂ X.left k).toIntLinearMap.baseChange ℚ
    let eY := (chowGroupSchemeStackHom ℂ X'.left k').toIntLinearMap.baseChange ℚ
    ∀
      (F : RefinedGysinGeometry i t d hW)
      (x : rationalChowGroup (schemeOverStack X').X k')
      (_ : eY x = (1 : ℚ) ⊗ₜ[ℤ] (tauCeti_chowEquiv X'.hom k').symm
        (Stacks.Chow.chowGroupDegreeEquiv C₀ X'.hom
        (show (m' : ℤ) - c = k' by omega)
        (Stacks.Chow.chowCohomologyCapFundamentalClass C₀ G₀ X'.hom m' c α)))
      (z : rationalChowGroup (schemeOverStack X).X k)
      (_ : eX z =
          (1 : ℚ) ⊗ₜ[ℤ] (tauCeti_chowEquiv X.hom k).symm
            (Stacks.Chow.chowGroupDegreeEquiv C₀ X.hom
        (show (m : ℤ) - c = k by omega)
        (Stacks.Chow.chowCohomologyCapFundamentalClass C₀ G₀ X.hom m c
          (Stacks.Chow.chowCohomologyRestrictionOfEq C₀ X.hom X'.hom (Over.w f) G₀
            (Stacks.Chow.gysinSystemOfInvertible_isNaturalUnderBaseChangeIso C₀) c α))))
      (χ : StackOver.Hom (F.deformation.zero.toStackOver F.deformation.total) (schemeOverStack X))
      (_ : χ.left = F.embed.left.vcomp ((bundleProj hW.1 F.bundle).left.vcomp
        (StackOver.twoFibreProductSnd t i).left))
      (hf : IsFlatMorphismDMStacks χ.left)
      (hr : IsPureRelativeDimensionDMStacks χ.left (0 + d + 0)),
      rationalChowReindex (X := (F.deformation.zero.toStackOver F.deformation.total).X)
        (show (k : ℤ) + ((0 + d + 0 : ℕ) : ℤ) = k' by omega)
        (rationalChowFlatPullback F.coneFinite hX χ hf (0 + d + 0) hr k z) =
        stackDeformationSpecialization F.deformation hY F.deformationFinite F.parameterFlat
          F.openFlat F.openDim k' x := by
  intro t W hW eX eY F x hx z hz χ hχ hf hr
  obtain ⟨T, hno, hsep, hqc, hft, hT, p, he, hp, u, huft, hu, hdim⟩ :=
    bigJFixed_deformation_chart X' m' hY F.deformation F.deformationFinite
      F.parameterFlat F.openFlat F.openDim
  obtain ⟨hC, hU, hι, hj, hjdim, hspec⟩ := stackDeformationSpecialization_spec F.deformation
    hY F.deformationFinite F.parameterFlat F.openFlat F.openDim k'
  have hopen := bigJFixed_cap_open X' m' hY F.deformation F.deformationFinite
    F.parameterFlat F.openFlat F.openDim T hT p he hp u hu hdim c k' h' α x hx hU hj hjdim
  have hzero := bigJFixed_cap_zero X X' m m' f c k k' h h' d hd hX hY i hi α F z hz χ hχ hf hr
    T hT p he hp u hu hdim hC hι
  exact hzero.symm.trans (hspec x _ hopen).symm

end HodgeAtoms
