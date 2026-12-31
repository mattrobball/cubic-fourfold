module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.complex_gysin_one_restrict
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.signed_euler_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv.api
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.NormalOrientation
import SymplecticGeometry.Topology.VectorBundle.Orientation.Complex.Structure
import SymplecticGeometry.AlgebraicTopology.Cohomology.LinearCongr
import TauCeti.Geometry.Symplectic.Manifold.Orientation

public section

set_option linter.style.haveILetI false

open Set CategoryTheory Manifold Bundle TauCeti MonoidalCategory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace HodgeAtoms

/-- Changing the linear structure of the integral coefficients does not change the complex
image of a class. -/
private theorem complexImage_linearCongr (X : TopCat.{0}) (n : ℕ)
    {L₁ : Linear ℤ (ModuleCat.{0} ℤ)} (e : L₁ = ModuleCat.instLinear)
    (a : @TopCat.singularCohomology (ModuleCat.{0} ℤ) _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L₁
      (ModuleCat.of ℤ (ULift.{0} ℤ)) X n)
    (b : @TopCat.singularCohomology (ModuleCat.{0} ℤ) _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _
      ModuleCat.instLinear (ModuleCat.of ℤ (ULift.{0} ℤ)) X n) (h : HEq a b) :
    (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℂ X).1 n).hom
        (((singularCoefficientChange (Int.castRingHom ℂ) X).1.2 n).hom
          (TopCat.singularCohomologyLinearCongr e X (ModuleCat.of ℤ (ULift.{0} ℤ))
            (ModuleCat.of ℤ (ULift.{0} ℤ)) n a)) =
      singularCohomologyULiftEquiv ℂ X n
        ((singularCoefficientChange (Int.castRingHom ℂ) X).1.2 n b) := by
  subst e
  cases h
  rw [TopCat.singularCohomologyLinearCongr_refl]
  exact (singularCohomologyULiftEquiv_apply ℂ X n _).symm

/-- Test the self-intersection of a holomorphic embedding on a finite Borel
stage where the normal bundle becomes a sum of conjugate weight lines. -/
theorem borel_stage_gysin_unit_of_conjugate_normal
    (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (d r : ℕ) (D X : Type)
    [TopologicalSpace D] [T2Space D] [CompactSpace D]
    [ChartedSpace (Fin (d + 1) → ℂ) D] [IsManifold 𝓘(ℂ, Fin (d + 1) → ℂ) ω D]
    [TopologicalSpace X] [T2Space X] [CompactSpace X] [SecondCountableTopology X]
    [ChartedSpace (Fin (d + r + 1 + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (d + r + 1 + 1) → ℂ) ω X]
    (f : TauCeti.SmoothEmbedding 𝓘(ℂ, Fin (d + 1) → ℂ)
      𝓘(ℂ, Fin (d + r + 1 + 1) → ℂ) ω D X)
    (g : C(borelApproximation Y (2 * r + 2), D)) :
    letI := (complexChartTauOrientation (d + 1) D).choose
    letI := (complexChartTauOrientation (d + r + 1 + 1) X).choose
    letI : IsManifold 𝓘(ℂ, Fin (d + 1) → ℂ) ∞ D := IsManifold.of_le le_top
    letI : IsManifold 𝓘(ℂ, Fin (d + r + 1 + 1) → ℂ) ∞ X := IsManifold.of_le le_top
    let fR := f.restrictScalars ℝ (n := ∞) le_top (by simp)
    let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    let P := Fin (r + 1) → ℂ
    let hdim : Module.finrank ℝ P =
        Module.finrank ℝ (Fin (d + r + 1 + 1) → ℂ) -
          Module.finrank ℝ (Fin (d + 1) → ℂ) := by
      simp only [P, finrank_real_eq_two_mul_finrank_complex, Module.finrank_fin_fun]
      omega
    letI := fR.normalSpaceFiberBundle hn hdim
    letI := fR.normalSpaceVectorBundle hn hdim
    let J := SmoothAlmostComplexStructure.ofComplexManifold (Fin (d + r + 1 + 1) → ℂ) X
    let hJ := f.mapsTo_ofComplexManifold_tangentRange_restrictScalars (n := ∞) le_top (by simp) hn
    let JN := fR.normalComplexStructure hn J hdim hJ
    letI : Fact (Module.finrank ℝ P = 2 * Module.finrank ℂ P) :=
      ⟨finrank_real_eq_two_mul_finrank_complex⟩
    let s := 2 * r + 2
    let p := finiteModelProjectiveProjection Y s
    let E := (⇑p) *ᵖ (weightOneLineBundle s).Fiber
    let M := (⇑g) *ᵖ JN.Fiber
    ∀ φ : ∀ b, M b ≃L⋆[ℂ] iteratedWhitney E r b,
      (Continuous fun v : TotalSpace P M =>
        TotalSpace.mk' (iteratedWhitneyFibre r) v.proj (φ v.proj v.snd)) →
      DirectSum.of (borelRingFamily Y) s
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom g) s).hom (
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
              (TopCat.ofHom ⟨f, f.isEmbedding.continuous⟩) (2 * r + 2)).hom
            (bettiOrientedGysinPushforward ℂ (2 * (d + 1)) (2 * (d + r + 1 + 1)) D X
              (complexChartTauOrientation (d + 1) D).choose_spec.choose
              (complexChartTauOrientation (d + r + 1 + 1) X).choose_spec.choose
              (TopCat.ofHom ⟨f, f.isEmbedding.continuous⟩) 0 (2 * r + 2) (by omega)
              (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of D))))) =
          (-borelLambda Y ℂ) ^ (r + 1) := by
  intro fR hn P hdim J hJ JN s p E M φ hφ
  letI := fR.normalSpaceFiberBundle hn hdim
  letI := fR.normalSpaceVectorBundle hn hdim
  letI : Fact (Module.finrank ℝ P = 2 * Module.finrank ℂ P) :=
    ⟨finrank_real_eq_two_mul_finrank_complex⟩
  have h := bettiOrientedGysinPushforward_complexChart_zero_one_pullback d r D X f
  dsimp only at h
  rw [h]
  have he := borel_signedEulerClass_pullback Y JN.Fiber
    (Module.finrank_fin_fun ℂ : Module.finrank ℂ P = r + 1) g φ hφ
  have h2 := complexImage_linearCongr (TopCat.of D) (2 * r + 2)
    (Subsingleton.elim _ _ : Linear.preadditiveIntLinear = ModuleCat.instLinear)
    (TauCeti.complexEulerClass P JN.Fiber
      (Module.finrank_fin_fun ℂ : Module.finrank ℂ P = r + 1)) _ HEq.rfl
  exact (congrArg (fun z => DirectSum.of (borelRingFamily Y) s
    ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
      (TopCat.ofHom g) s).hom ((-1 : ℂ) ^ (r + 1) • z))) h2).trans he

end HodgeAtoms
