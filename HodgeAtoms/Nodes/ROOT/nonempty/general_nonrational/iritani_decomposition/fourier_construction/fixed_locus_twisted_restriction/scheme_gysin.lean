module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.DimensionClassCodimension
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.CodimensionGysinFunctoriality
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme_hom
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scheme_gysin.operational
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scheme_gysin.specialization
import HodgeAtoms.Nodes.«def».chow.refined_gysin.api
import HodgeAtoms.Nodes.«def».chow.vector_bundle_homotopy
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence
import HodgeAtoms.Nodes.Concepts.normal_cone_bundle_virtual_pullback.flat_pullback_bundleProj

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

/-- Comparison for the regular matching immersion on evaluation schemes, tested at the identity. -/
theorem bigJFixed_scheme_gysin (X X' : Over S)
    [AlgebraicGeometry.IsIntegral X.left] [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [LocallyOfFiniteType (X.left ↘ S)]
    [AlgebraicGeometry.IsIntegral X'.left] [IsLocallyNoetherian X'.left] [IsProjective X'.hom]
    [LocallyOfFiniteType (X'.left ↘ S)]
    (m m' : ℕ) [SmoothOfRelativeDimension m X.hom] [SmoothOfRelativeDimension m' X'.hom]
    [Smooth X.hom] [Smooth X'.hom] (f : X ⟶ X') [LocallyOfFiniteType f.left]
    (c k k' : ℕ) (h : 2 * c + 2 * k = 2 * m) (h' : 2 * c + 2 * k' = 2 * m')
    (γ : TauCeti.AlgebraicGeometry.Chow.ChowGroup X'.left (k' : ℤ) →+
        TauCeti.AlgebraicGeometry.Chow.ChowGroup X.left (k : ℤ))
    (hγ : ∀ a, chowGroupToCodimension X.hom k c (tauCeti_chowEquiv X.hom k (γ a)) =
      Stacks.Chow.codimensionGysin X.hom X'.hom (Over.w f) c
        (chowGroupToCodimension X'.hom k' c (tauCeti_chowEquiv X'.hom k' a)))
    (d : ℕ) (hd : m + d = m')
    (hX : IsSeparatedDMFiniteType (schemeOverStack X))
    (hY : IsSeparatedDMFiniteType (schemeOverStack X'))
    (i : StackOver.Hom (schemeOverStack X) (schemeOverStack X'))
    (hi : i.left = schemeStackMap f.left)
    (hreg : IsStackRegularClosedImmersionOfCodimension d i.left) :
    let t : StackOver.Hom (schemeOverStack X') (schemeOverStack X') := 𝟙 (schemeOverStack X').toOver
    let W := StackOver.twoFibreProduct t i
    let hW := twoFibreProduct_dmFiniteType hX hY hY i t
    let p : StackOver.Hom W (schemeOverStack X) := StackOver.twoFibreProductSnd t i
    let eX := (chowGroupSchemeStackHom ℂ X.left k).toIntLinearMap.baseChange ℚ
    let eY := (chowGroupSchemeStackHom ℂ X'.left k').toIntLinearMap.baseChange ℚ
    ∀ (hp : IsProperMorphismDMStacks hW hX p)
      (z : rationalChowGroup (schemeOverStack X').X k'),
      eX (rationalChowReindex (X := (schemeOverStack X).X)
          (show (k' : ℤ) - d = k by omega)
          (chowProperPushforward ℂ _ hW hX p hp 
            (refinedGysin hX hY hY i t d hreg k' z))) =
        γ.toIntLinearMap.baseChange ℚ (eY z) := by
  intro t W hW p eX eY hp z
  obtain ⟨F, hF⟩ := refinedGysin_eq_gysin hX hY hY i t d hreg
  rw [hF]
  have pure (u : Stack.ChowGroup (schemeStack X'.left) k') :
      let x := (1 : ℚ) ⊗ₜ[ℤ] u
      eX (rationalChowReindex (X := (schemeOverStack X).X)
          (show (k' : ℤ) - d = k by omega)
          (chowProperPushforward ℂ _ hW hX p hp (F.gysin hY k' x))) =
        γ.toIntLinearMap.baseChange ℚ (eY x) := by
    intro x
    let a := chowGroupSchemeStackHom ℂ X'.left k' u
    obtain ⟨α, ha, hb⟩ := bigJFixed_gysin_operational X X' m m' f c k k' h h' a (γ a) (hγ a)
    have hx : eY x = (1 : ℚ) ⊗ₜ[ℤ] a := by
      change (chowGroupSchemeStackHom ℂ X'.left k').toIntLinearMap.baseChange ℚ
        ((1 : ℚ) ⊗ₜ[ℤ] u) = _
      rw [LinearMap.baseChange_tmul]
      rfl
    obtain ⟨y, hy, hy'⟩ := bigJFixed_gysin_specialization X X' m m' f c k k' h h'
      d hd hX hY i hi α hp F x (by rw [ha, AddEquiv.symm_apply_apply]; exact hx)
    have hxy := (rationalChowReindex_flatPullback_gysin F hY k' x).trans hy'.symm
    have hcancel := congrArg (rationalChowReindex
      (X := (bundleTotalSpace hW.1 F.bundle).X) (Int.sub_add_cancel (k' : ℤ) d).symm) hxy
    rw [rationalChowReindex_trans_apply, rationalChowReindex_trans_apply,
      rationalChowReindex_rfl, rationalChowReindex_rfl] at hcancel
    have heq : F.gysin hY k' x = y :=
      (rationalChowVectorBundleHomotopy W hW d F.normalModule F.bundle
        F.normalFinite F.normalFlat F.normalDim ((k' : ℤ) - d)).1 hcancel
    rw [heq, hy, hb, AddEquiv.symm_apply_apply, hx, LinearMap.baseChange_tmul]
    rfl
  let L := eX.comp ((rationalChowReindex (X := (schemeOverStack X).X)
    (show (k' : ℤ) - d = k by omega)).comp
      ((chowProperPushforward ℂ _ hW hX p hp).comp (F.gysin hY k')))
  let R : rationalChowGroup (schemeOverStack X').X k' →ₗ[ℚ]
      ℚ ⊗[ℤ] TauCeti.AlgebraicGeometry.Chow.ChowGroup X.left (k : ℤ) :=
    (γ.toIntLinearMap.baseChange ℚ).comp eY
  have heq : L = R := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro q u
    have he : q ⊗ₜ[ℤ] u = q • ((1 : ℚ) ⊗ₜ[ℤ] u) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [he]
    let w := (1 : ℚ) ⊗ₜ[ℤ] u
    have hw : L w = R w := pure u
    exact (L.map_smul q w).trans ((congrArg (q • ·) hw).trans (R.map_smul q w).symm)
  exact DFunLike.congr_fun heq z

end HodgeAtoms
