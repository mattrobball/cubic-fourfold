module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring
public import Mathlib.Geometry.Manifold.SmoothEmbedding
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.complex_gysin_one_restrict
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.signed_euler_pullback
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.HolomorphicEmbedding
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.NormalOrientation
import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.RestrictScalars
import TauCeti.Geometry.Symplectic.Manifold.Orientation
import SymplecticGeometry.Topology.VectorBundle.Orientation.Complex.Structure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv.api
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.NormalOrientation
import SymplecticGeometry.Topology.VectorBundle.Orientation.Complex.Structure
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.api
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.stage_isSmoothEmbedding
import SymplecticGeometry.AlgebraicTopology.Cohomology.LinearCongr
import TauCeti.Geometry.Symplectic.Manifold.Orientation
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.stage_gysin_normal
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.ratio_frames
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.stage_normal_frames

public section

set_option linter.style.haveILetI false

open Set CategoryTheory Manifold Bundle TauCeti MonoidalCategory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace HodgeAtoms

/-- The value of the stage pushforward of `1` along a normal bundle with frames of weight one. -/
private theorem stage_gysin_one_of_normal_frames (r s a b : ℕ) (hs : s = 2 * r + 2) (ha0 : 0 < a)
    (hb : b = a + (r + 1)) (D X : Type)
    [TopologicalSpace D] [T2Space D] [CompactSpace D]
    [ChartedSpace (Fin a → ℂ) D] [IsManifold 𝓘(ℂ, Fin a → ℂ) ω D]
    [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (Fin b → ℂ) X] [IsManifold 𝓘(ℂ, Fin b → ℂ) ω X]
    (f : TauCeti.SmoothEmbedding 𝓘(ℂ, Fin a → ℂ) 𝓘(ℂ, Fin b → ℂ) ω D X)
    (g : C(borelApproximation PUnit.{1} s, D))
    (hfr :
    letI : IsManifold 𝓘(ℂ, Fin a → ℂ) ∞ D := IsManifold.of_le le_top
    letI : IsManifold 𝓘(ℂ, Fin b → ℂ) ∞ X := IsManifold.of_le le_top
    let fR := f.restrictScalars ℝ (n := ∞) le_top (by simp)
    let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    let P := Fin (r + 1) → ℂ
    let hdim : Module.finrank ℝ P =
        Module.finrank ℝ (Fin b → ℂ) - Module.finrank ℝ (Fin a → ℂ) := by
      simp only [P, finrank_real_eq_two_mul_finrank_complex, Module.finrank_fin_fun]
      omega
    letI := fR.normalSpaceFiberBundle hn hdim
    letI := fR.normalSpaceVectorBundle hn hdim
    let J := SmoothAlmostComplexStructure.ofComplexManifold (Fin b → ℂ) X
    let hJ := f.mapsTo_ofComplexManifold_tangentRange_restrictScalars (n := ∞) le_top (by simp) hn
    let JN := fR.normalComplexStructure hn J hdim hJ
    letI : Fact (Module.finrank ℝ P = 2 * Module.finrank ℂ P) :=
      ⟨finrank_real_eq_two_mul_finrank_complex⟩
    ∃ σ : Fin (s + 1) → ∀ q : borelApproximation PUnit.{1} s, P ≃L[ℂ] JN.Fiber (g q),
      (∀ i, ContinuousOn
        (fun z : borelApproximation PUnit.{1} s × P =>
          (⟨g z.1, σ i z.1 z.2⟩ : TotalSpace P JN.Fiber))
        ((finiteModelProjectiveProjection PUnit.{1} s ⁻¹'
          TauCeti.ComplexProjectiveSpace.affineOpen i) ×ˢ univ)) ∧
      ∀ i j q,
        finiteModelProjectiveProjection PUnit.{1} s q ∈
          TauCeti.ComplexProjectiveSpace.affineOpen i →
        finiteModelProjectiveProjection PUnit.{1} s q ∈
          TauCeti.ComplexProjectiveSpace.affineOpen j →
        ∀ x : P, σ i q x = σ j q (TauCeti.ComplexProjectiveSpace.ratio i j
          (finiteModelProjectiveProjection PUnit.{1} s q) • x)) :
    letI := (complexChartTauOrientation a D).choose
    letI := (complexChartTauOrientation b X).choose
    DirectSum.of (borelRingFamily PUnit.{1}) s
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom g) s).hom (
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
              (TopCat.ofHom ⟨f, f.isEmbedding.continuous⟩) s).hom
            (bettiOrientedGysinPushforward ℂ (2 * a) (2 * b) D X
              (complexChartTauOrientation a D).choose_spec.choose
              (complexChartTauOrientation b X).choose_spec.choose
              (TopCat.ofHom ⟨f, f.isEmbedding.continuous⟩) 0 s (by omega)
              (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of D))))) =
          (-borelLambda PUnit.{1} ℂ) ^ (r + 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, a = d + 1 := ⟨a - 1, by omega⟩
  obtain rfl : b = d + r + 1 + 1 := by omega
  subst hs
  haveI : SecondCountableTopology X :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin (d + r + 1 + 1) → ℂ) X
  obtain ⟨σ, hσ, hratio⟩ := hfr
  letI : IsManifold 𝓘(ℂ, Fin (d + 1) → ℂ) ∞ D := IsManifold.of_le le_top
  letI : IsManifold 𝓘(ℂ, Fin (d + r + 1 + 1) → ℂ) ∞ X := IsManifold.of_le le_top
  let fR := f.restrictScalars ℝ (n := ∞) le_top (by simp)
  let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let P := Fin (r + 1) → ℂ
  let hdim : Module.finrank ℝ P =
      Module.finrank ℝ (Fin (d + r + 1 + 1) → ℂ) - Module.finrank ℝ (Fin (d + 1) → ℂ) := by
    simp only [P, finrank_real_eq_two_mul_finrank_complex, Module.finrank_fin_fun]
    omega
  letI := fR.normalSpaceFiberBundle hn hdim
  letI := fR.normalSpaceVectorBundle hn hdim
  let J := SmoothAlmostComplexStructure.ofComplexManifold (Fin (d + r + 1 + 1) → ℂ) X
  let hJ := f.mapsTo_ofComplexManifold_tangentRange_restrictScalars (n := ∞) le_top (by simp) hn
  let JN := fR.normalComplexStructure hn J hdim hJ
  letI : Fact (Module.finrank ℝ P = 2 * Module.finrank ℂ P) :=
    ⟨finrank_real_eq_two_mul_finrank_complex⟩
  obtain ⟨φ, hφ⟩ := exists_conjugate_whitney_of_ratio_frames JN.Fiber
    (Module.finrank_fin_fun ℂ : Module.finrank ℂ P = r + 1)
    (finiteModelProjectiveProjection PUnit.{1} (2 * r + 2)) g σ hσ hratio
  exact borel_stage_gysin_unit_of_conjugate_normal PUnit.{1} d r D X f g φ hφ

/-- The value at a fixed point of normal weight minus one, on one stage. -/
private theorem stage_fixed_point_value {F W : Type}
    [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    [TopologicalSpace W] [MulAction ℂˣ W] [ContinuousSMul ℂˣ W]
    (d e r s a b : ℕ) (he : e = d + (r + 1)) (hb : b = a + (r + 1))
    (hs : s = 2 * r + 2) (ha0 : 0 < a)
    [ChartedSpace (Fin d → ℂ) F] [ChartedSpace (Fin e → ℂ) W]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω F] [IsManifold 𝓘(ℂ, Fin e → ℂ) ω W]
    (h : C(F, W)) (hh : ∀ (t : ℂˣ) (y : F), h (t • y) = t • h y)
    (hemb : Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) ω h)
    (y : F) (hy : ∀ t : ℂˣ, t • y = y)
    (hact : ∀ t : ℂˣ,
      MDifferentiableAt 𝓘(ℂ, Fin e → ℂ) 𝓘(ℂ, Fin e → ℂ) (fun w : W => t • w) (h y))
    (hweight : ∀ t : ℂˣ,
      let A : (Fin e → ℂ) →L[ℂ] (Fin e → ℂ) :=
        mfderiv 𝓘(ℂ, Fin e → ℂ) 𝓘(ℂ, Fin e → ℂ) (fun w : W => t • w) (h y)
      let B : (Fin d → ℂ) →L[ℂ] (Fin e → ℂ) :=
        mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) h y
      ∀ v : Fin e → ℂ, ∃ u : Fin d → ℂ, A v = ((t : ℂ)⁻¹) • v + B u)
    [T2Space (borelApproximation F s)] [CompactSpace (borelApproximation F s)]
    [T2Space (borelApproximation W s)] [CompactSpace (borelApproximation W s)]
    [ChartedSpace (Fin a → ℂ) (borelApproximation F s)]
    [IsManifold 𝓘(ℂ, Fin a → ℂ) ω (borelApproximation F s)]
    [ChartedSpace (Fin b → ℂ) (borelApproximation W s)]
    [IsManifold 𝓘(ℂ, Fin b → ℂ) ω (borelApproximation W s)]
    (hsliceF : ∀ i : Fin (s + 1),
      IsLocalDiffeomorph (N := borelApproximation F s) (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
        𝓘(ℂ, Fin a → ℂ) ω
        (fun p : (Fin s → ℂ) × F =>
          let v : Fin (s + 1) → ℂ := i.insertNth 1 p.1
          (TauCeti.BalancedProduct.mk ℂˣ (E := {v : Fin (s + 1) → ℂ // v ≠ 0})
            ⟨v, by
              intro hv
              have h := congrFun hv i
              simp [v] at h⟩ p.2 : borelApproximation F s)))
    (hsliceW : ∀ i : Fin (s + 1),
      IsLocalDiffeomorph (N := borelApproximation W s) (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
        𝓘(ℂ, Fin b → ℂ) ω
        (fun p : (Fin s → ℂ) × W =>
          let v : Fin (s + 1) → ℂ := i.insertNth 1 p.1
          (TauCeti.BalancedProduct.mk ℂˣ (E := {v : Fin (s + 1) → ℂ // v ≠ 0})
            ⟨v, by
              intro hv
              have h := congrFun hv i
              simp [v] at h⟩ p.2 : borelApproximation W s)))
    (hstage : Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin a → ℂ) 𝓘(ℂ, Fin b → ℂ) ω
      (borelApproximationMap h hh s)) :
    letI := (complexChartTauOrientation a (borelApproximation F s)).choose
    letI := (complexChartTauOrientation b (borelApproximation W s)).choose
    DirectSum.lof ℂ ℕ (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) PUnit.{1} k : Type)) s
      ((borelRestriction (ModuleCat.of ℂ ℂ) (ContinuousMap.const PUnit.{1} y)
          (fun t _ => (hy t).symm) s).hom
        ((borelRestriction (ModuleCat.of ℂ ℂ) h hh s).hom
          (bettiOrientedGysinPushforward ℂ (2 * a) (2 * b)
            (borelApproximation F s) (borelApproximation W s)
            (complexChartTauOrientation a (borelApproximation F s)).choose_spec.choose
            (complexChartTauOrientation b (borelApproximation W s)).choose_spec.choose
            (borelApproximationMap h hh s) 0 s (by omega)
            (TopCat.singularCohomologyZeroOne (k := ℂ)
              (TopCat.of (borelApproximation F s)))))) =
      (-borelLambda PUnit.{1} ℂ) ^ (r + 1) := by
  let fs : TauCeti.SmoothEmbedding 𝓘(ℂ, Fin a → ℂ) 𝓘(ℂ, Fin b → ℂ) ω
      (borelApproximation F s) (borelApproximation W s) :=
    ⟨⟨borelApproximationMap h hh s, hstage.contMDiff⟩, hstage⟩
  exact stage_gysin_one_of_normal_frames r s a b hs ha0 hb
    (borelApproximation F s) (borelApproximation W s) fs
    (borelApproximationMap (ContinuousMap.const PUnit.{1} y) (fun t _ => (hy t).symm) s).hom
    (exists_stage_normal_frames d e r s a b he hb h hh hemb y hy hact hweight
      hsliceF hsliceW fs (fun q => rfl))

/-- **Euler class at a fixed point of normal weight minus one.** Let `f : F → W` be an equivariant
holomorphic embedding of complex manifolds whose finite Borel stages are compact complex manifolds,
and let `y` be a fixed point of `F` such that every `t` acts on the normal space of `f` at `y` as
multiplication by `t⁻¹`. Then the restriction to `y` of `f^* f_* 1` is `(-λ)` to the codimension. -/
@[blueprint "borel_gysin_fixed_point_weight_neg_one"]
theorem finiteBorelComplexGysin_fixedPoint_weight_neg_one {F W : Type}
    [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    [TopologicalSpace W] [MulAction ℂˣ W] [ContinuousSMul ℂˣ W]
    (d e : ℕ) (hlt : d < e)
    [ChartedSpace (Fin d → ℂ) F] [ChartedSpace (Fin e → ℂ) W]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω F] [IsManifold 𝓘(ℂ, Fin e → ℂ) ω W]
    (f : C(F, W)) (hf : ∀ (t : ℂˣ) (y : F), f (t • y) = t • f y)
    (hfemb : Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) ω f)
    (hF : BorelStageComplexManifolds F d) (hW : BorelStageComplexManifolds W e)
    (y : F) (hy : ∀ t : ℂˣ, t • y = y)
    (hact : ∀ t : ℂˣ, MDifferentiableAt 𝓘(ℂ, Fin e → ℂ) 𝓘(ℂ, Fin e → ℂ) (fun w : W => t • w) (f y))
    (hweight : ∀ t : ℂˣ,
      let A : (Fin e → ℂ) →L[ℂ] (Fin e → ℂ) :=
        mfderiv 𝓘(ℂ, Fin e → ℂ) 𝓘(ℂ, Fin e → ℂ) (fun w : W => t • w) (f y)
      let B : (Fin d → ℂ) →L[ℂ] (Fin e → ℂ) :=
        mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) f y
      ∀ v : Fin e → ℂ, ∃ u : Fin d → ℂ, A v = ((t : ℂ)⁻¹) • v + B u) :
    borelCohomologyRingPullback (R := ℂ) (ContinuousMap.const PUnit.{1} y)
        (fun t _ => (hy t).symm)
        (borelCohomologyRingPullback (R := ℂ) f hf
          (finiteBorelComplexGysin (R := ℂ) d e hlt.le f hf hF hW 1)) =
      (-borelLambda PUnit.{1} ℂ) ^ (e - d) := by
  obtain ⟨r, rfl⟩ : ∃ r, e = d + (r + 1) := ⟨e - d - 1, by omega⟩
  have h1 := finiteBorelComplexGysin_pullback_one d (d + (r + 1)) hlt.le f hf hF hW
  dsimp only at h1
  rw [h1]
  refine (borelCohomologyRingPullback_apply_of _ _ _ _).trans ?_
  have hr : d + (r + 1) - d = r + 1 := by omega
  rw [show (-borelLambda PUnit.{1} ℂ) ^ (d + (r + 1) - d) =
    (-borelLambda PUnit.{1} ℂ) ^ (r + 1) from congrArg _ hr]
  let s := 2 * (d + (r + 1) - d)
  letI := (hF s).choose
  letI := (hF s).choose_spec.choose
  letI := (hF s).choose_spec.choose_spec.choose
  letI := (hF s).choose_spec.choose_spec.choose_spec.1
  letI := (hW s).choose
  letI := (hW s).choose_spec.choose
  letI := (hW s).choose_spec.choose_spec.choose
  letI := (hW s).choose_spec.choose_spec.choose_spec.1
  exact stage_fixed_point_value d (d + (r + 1)) r s (d + s) (d + (r + 1) + s) rfl (by omega)
    (by omega) (by omega) f hf hfemb y hy hact hweight
    (hF s).choose_spec.choose_spec.choose_spec.2 (hW s).choose_spec.choose_spec.choose_spec.2
    (borelApproximationMap_isSmoothEmbedding_stage f hf hfemb hF hW s)

end HodgeAtoms
