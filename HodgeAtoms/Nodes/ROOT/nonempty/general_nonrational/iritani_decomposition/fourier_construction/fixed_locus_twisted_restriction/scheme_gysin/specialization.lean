module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.DimensionClassCodimension
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.CodimensionGysinFunctoriality
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme_hom
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scheme_gysin.cap_fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.virtual_nodal_grr.section_gysin_embed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.stabilization_pullback_evaluation_cycle_helpers
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence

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

/-- Specializing a cap on the deformation gives the bundle pullback of the restricted cap. -/
theorem bigJFixed_gysin_specialization (X X' : Over S)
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
    let W := StackOver.twoFibreProduct t i
    let hW := twoFibreProduct_dmFiniteType hX hY hY i t
    let p := StackOver.twoFibreProductSnd t i
    let eX := (chowGroupSchemeStackHom ℂ X.left k).toIntLinearMap.baseChange ℚ
    let eY := (chowGroupSchemeStackHom ℂ X'.left k').toIntLinearMap.baseChange ℚ
    ∀ (hp : IsProperMorphismDMStacks hW hX p)
      (F : RefinedGysinGeometry i t d hW)
      (x : rationalChowGroup (schemeOverStack X').X k')
      (_ : eY x = (1 : ℚ) ⊗ₜ[ℤ] (tauCeti_chowEquiv X'.hom k').symm
        (Stacks.Chow.chowGroupDegreeEquiv C₀ X'.hom
        (show (m' : ℤ) - c = k' by omega)
        (Stacks.Chow.chowCohomologyCapFundamentalClass C₀ G₀ X'.hom m' c α))),
      ∃ y : rationalChowGroup W.X ((k' : ℤ) - d),
        eX (rationalChowReindex (X := (schemeOverStack X).X)
          (show (k' : ℤ) - d = k by omega)
          (chowProperPushforward ℂ _ hW hX p hp y)) =
          (1 : ℚ) ⊗ₜ[ℤ] (tauCeti_chowEquiv X.hom k).symm
            (Stacks.Chow.chowGroupDegreeEquiv C₀ X.hom
        (show (m : ℤ) - c = k by omega)
        (Stacks.Chow.chowCohomologyCapFundamentalClass C₀ G₀ X.hom m c
          (Stacks.Chow.chowCohomologyRestrictionOfEq C₀ X.hom X'.hom (Over.w f) G₀
            (Stacks.Chow.gysinSystemOfInvertible_isNaturalUnderBaseChangeIso C₀) c α))) ∧
        rationalChowReindex (X := (bundleTotalSpace hW.1 F.bundle).X)
          (Int.sub_add_cancel (k' : ℤ) d)
          (rationalChowFlatPullback F.normalFinite hW (bundleProj hW.1 F.bundle)
            F.normalFlat d F.normalDim ((k' : ℤ) - d) y) =
          chowProperPushforward ℂ k' F.coneFinite F.normalFinite F.embed F.embedProper
            (stackDeformationSpecialization F.deformation hY F.deformationFinite F.parameterFlat
              F.openFlat F.openDim k' x) := by
  intro t W hW p eX eY hp F x hx
  obtain ⟨he, hs⟩ := refinedGysinGeometry_embed_isFiberwiseEquiv_of_id hX hY i hW F
  obtain ⟨-, hpf, hpd⟩ := equiv_isProper_flat_pureDimensionZero hW hX p hs
  obtain ⟨-, hef, hed⟩ :=
    equiv_isProper_flat_pureDimensionZero F.coneFinite F.normalFinite F.embed he
  let u := (tauCeti_chowEquiv X.hom k).symm
    (Stacks.Chow.chowGroupDegreeEquiv C₀ X.hom (show (m : ℤ) - c = k by omega)
      (Stacks.Chow.chowCohomologyCapFundamentalClass C₀ G₀ X.hom m c
        (Stacks.Chow.chowCohomologyRestrictionOfEq C₀ X.hom X'.hom (Over.w f) G₀
          (Stacks.Chow.gysinSystemOfInvertible_isNaturalUnderBaseChangeIso C₀) c α)))
  let ex := (exists_addEquiv_chowGroup_schemeStack ℂ X.left k).choose
  let z := (1 : ℚ) ⊗ₜ[ℤ] ex.symm u
  have hz : eX z = (1 : ℚ) ⊗ₜ[ℤ] u := by
    dsimp only [eX, z]
    rw [LinearMap.baseChange_tmul, chowGroupSchemeStackHom_eq_chosen_toAddMonoidHom]
    exact congrArg (fun a => (1 : ℚ) ⊗ₜ[ℤ] a) (ex.apply_symm_apply u)
  let a := (k' : ℤ) - d
  let e : (k : ℤ) + (0 : ℕ) = a := by dsimp [a]; omega
  let b := rationalChowFlatPullback hW hX p hpf 0 hpd k z
  refine ⟨rationalChowReindex (X := W.X) e b, ?_, ?_⟩
  · rw [← chowProperPushforward_reindex hW hX p hp,
      rationalChowReindex_trans]
    have hpb := chowProperPushforward_flatPullback_of_equiv hW hX p hs hp hpf hpd k z
    rw [hpb]
    exact hz
  · let N := bundleTotalSpace hW.1 F.bundle
    let π := bundleProj hW.1 F.bundle
    let q : StackOver.Hom N (schemeOverStack X) :=
      Over.homMk (π.left ≫ p.left) (by rw [Category.assoc, Over.w p, Over.w π])
    obtain ⟨hq, hqd, hqz⟩ := rationalChowFlatPullback_comp F.normalFinite hW hX π p
      F.normalFlat hpf d 0 F.normalDim hpd k
    let χ : StackOver.Hom (F.deformation.zero.toStackOver F.deformation.total)
        (schemeOverStack X) :=
      Over.homMk (F.embed.left ≫ q.left) (by rw [Category.assoc, Over.w q, Over.w F.embed])
    obtain ⟨hc, hcd, hcz⟩ := rationalChowFlatPullback_comp F.coneFinite F.normalFinite hX
      F.embed q hef hq 0 (0 + d) hed hqd k
    have hsp := bigJFixed_gysin_cap_fibre X X' m m' f c k k' h h' d hd hX hY i hi α
      F x hx z hz χ rfl hc hcd
    let v := rationalChowFlatPullback F.normalFinite hX q hq (0 + d) hqd k z
    let l : (k : ℤ) + ((0 + d : ℕ) : ℤ) = k' := by omega
    have hsp' : stackDeformationSpecialization F.deformation hY F.deformationFinite
        F.parameterFlat F.openFlat F.openDim k' x =
        rationalChowReindex (Int.add_zero (k' : ℤ))
          (rationalChowFlatPullback F.coneFinite F.normalFinite F.embed hef 0 hed k'
            (rationalChowReindex (X := N.X) l v)) := by
      rw [← hsp, rationalChowFlatPullback_reindex]
      dsimp only [v]
      rw [← hcz z, rationalChowReindex_trans, rationalChowReindex_trans]
    rw [hsp', chowProperPushforward_flatPullback_of_equiv F.coneFinite F.normalFinite
      F.embed he F.embedProper hef hed]
    rw [rationalChowFlatPullback_reindex]
    dsimp only [b]
    rw [← hqz z, rationalChowReindex_trans, rationalChowReindex_trans]


end HodgeAtoms
