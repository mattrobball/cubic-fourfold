module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.kahler_form
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.projective_plane_integral
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.diffeomorphism
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import Mathlib.Tactic.FinCases

public section

open MvPolynomial TauCeti Projectivization
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace HodgeAtoms

attribute [-instance] AlgebraicGeometry.ComplexProjectiveSpace.instTopologicalSpace

/-- The vector `(y₀, -y₀, y₁, -y₁, y₂, -y₂)`. -/
local notation "emb(" y ")" => (![y 0, -y 0, y 1, -y 1, y 2, -y 2] : Fin 6 → ℂ)

/-- The injective linear map with values the vectors `(y₀, -y₀, y₁, -y₁, y₂, -y₂)`. -/
theorem exists_planeLinearMap : ∃ L : (Fin (2 + 1) → ℂ) →ₗ[ℂ] (Fin (5 + 1) → ℂ),
    Function.Injective L ∧ ∀ y, L y = emb(y) := by
  refine ⟨{ toFun := fun y => emb(y), map_add' := fun y z => ?_, map_smul' := fun c y => ?_ },
    fun y z h => ?_, fun y => rfl⟩
  · funext i; fin_cases i <;> simp <;> ring
  · funext i; fin_cases i <;> simp
  · funext i
    fin_cases i
    · exact congrFun h 0
    · exact congrFun h 2
    · exact congrFun h 4

namespace SmoothCubicEquation

variable (F : SmoothCubicEquation)

/-- **The plane in the Fermat cubic fourfold.** There is a smooth map from the projective plane to the
Fermat cubic fourfold that sends `[y]` to `[y₀ : -y₀ : y₁ : -y₁ : y₂ : -y₂]`, and its derivative is
the one of the linear map. -/
theorem exists_plane (hF : F.form = ∑ i, X i ^ 3) :
    ∃ k : ℙ ℂ (Fin (2 + 1) → ℂ) → F.Points, ContMDiff 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 4 → ℂ) ∞ k ∧
      ∀ y : puncturedSpace (Fin (2 + 1) → ℂ), ∃ x : puncturedSpace (Fin (5 + 1) → ℂ),
        (x : Fin (5 + 1) → ℂ) = emb((y : Fin (2 + 1) → ℂ)) ∧
        mkNonzero ℂ 5 x = F.toProjective (k (mkNonzero ℂ 2 y)) ∧
        ∀ e : Fin (2 + 1) → ℂ, mfderiv 𝓘(ℝ, Fin (5 + 1) → ℂ) 𝓘(ℝ, Fin 5 → ℂ) (mkNonzero ℂ 5) x emb(e) =
          mfderiv 𝓘(ℝ, Fin 4 → ℂ) 𝓘(ℝ, Fin 5 → ℂ) F.toProjective (k (mkNonzero ℂ 2 y))
            (mfderiv 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 4 → ℂ) k (mkNonzero ℂ 2 y)
              (mfderiv 𝓘(ℝ, Fin (2 + 1) → ℂ) 𝓘(ℝ, Fin 2 → ℂ) (mkNonzero ℂ 2) y e)) := by
  obtain ⟨L, hL, hLe⟩ := exists_planeLinearMap
  let m : ℙ ℂ (Fin (2 + 1) → ℂ) → ℙ ℂ (Fin (5 + 1) → ℂ) := Projectivization.map L hL
  have hms : ContMDiff 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 5 → ℂ) ∞ m :=
    contMDiff_map_restrictScalars L hL ∞
  have hmem (q : ℙ ℂ (Fin (2 + 1) → ℂ)) : ∃ p : F.Points, F.toProjective p = m q := by
    have h1 : m q ∈ Set.range F.toProjective := by
      rw [F.range_toProjective, hF]
      induction q using Projectivization.ind with
      | h y hy =>
        change Projectivization.map L hL (Projectivization.mk ℂ y hy) ∈ _
        rw [Projectivization.map_mk, mem_complexProjectiveZeroLocus]
        intro _ v hv
        rw [Projectivization.submodule_mk, Submodule.mem_span_singleton] at hv
        obtain ⟨c, rfl⟩ := hv
        rw [hLe]
        simp [Fin.sum_univ_six]
        ring
    exact h1
  choose k hk using hmem
  have hks : ContMDiff 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 4 → ℂ) ∞ k := by
    refine F.isSmoothEmbedding_real_toProjective.contMDiff_iff_comp.mpr ?_
    rw [show F.toProjective ∘ k = m from funext hk]
    exact hms
  refine ⟨k, hks, fun y => ?_⟩
  let Lc : (Fin (2 + 1) → ℂ) →L[ℝ] (Fin (5 + 1) → ℂ) :=
    (LinearMap.toContinuousLinearMap L).restrictScalars ℝ
  have hLc : Function.Injective Lc := hL
  have hmk (z : puncturedSpace (Fin (2 + 1) → ℂ)) :
      mkNonzero ℂ 5 (puncturedSpace.map Lc hLc z) = m (mkNonzero ℂ 2 z) :=
    mkNonzero_puncturedSpace_map L Lc hLc rfl z
  refine ⟨puncturedSpace.map Lc hLc y, (puncturedSpace.coe_map Lc hLc y).trans (hLe y),
    (hmk y).trans (hk _).symm, fun e => ?_⟩
  have h2 : MDifferentiableAt 𝓘(ℝ, Fin (2 + 1) → ℂ) 𝓘(ℝ, Fin 2 → ℂ) (mkNonzero ℂ 2) y :=
    (contMDiff_mkNonzero ℂ 2 1).mdifferentiableAt (by simp)
  have h5 : MDifferentiableAt 𝓘(ℝ, Fin (5 + 1) → ℂ) 𝓘(ℝ, Fin 5 → ℂ) (mkNonzero ℂ 5)
      (puncturedSpace.map Lc hLc y) := (contMDiff_mkNonzero ℂ 5 1).mdifferentiableAt (by simp)
  have hkd : MDifferentiableAt 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 4 → ℂ) k (mkNonzero ℂ 2 y) :=
    hks.mdifferentiableAt (by simp)
  have hjd : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℂ) 𝓘(ℝ, Fin 5 → ℂ) F.toProjective
      (k (mkNonzero ℂ 2 y)) :=
    F.isSmoothEmbedding_real_toProjective.contMDiff.mdifferentiableAt (by simp)
  have hmd : MDifferentiableAt 𝓘(ℝ, Fin (2 + 1) → ℂ) 𝓘(ℝ, Fin (5 + 1) → ℂ)
      (puncturedSpace.map Lc hLc) y :=
    (puncturedSpace.contMDiff_map (n := 1) Lc hLc).mdifferentiableAt (by simp)
  have hfun : mkNonzero ℂ 5 ∘ puncturedSpace.map Lc hLc =
      F.toProjective ∘ (k ∘ mkNonzero ℂ 2) := funext fun z => (hmk z).trans (hk _).symm
  have h3 := congrArg (fun T => T e) (mfderiv_comp y h5 hmd)
  have h4 := congrArg (fun T => T e) (mfderiv_comp y hjd (hkd.comp y h2))
  have h6 := congrArg (fun T => T e) (mfderiv_comp y hkd h2)
  have h7 := puncturedSpace.mfderiv_map_apply Lc hLc y e
  have h8 : emb(e) = Lc e := (hLe e).symm
  rw [h8]
  refine (congrArg _ h7.symm).trans (h3.symm.trans ?_)
  rw [hfun]
  exact h4.trans (congrArg _ h6)

/-- **A form with a nonzero integral over the plane is not exact.** Let `S` be a complex four-form on
the Fermat cubic fourfold. Suppose that on the tangent vectors of the plane at `[y]` that are the images
of `e`, `i e`, `f`, `i f`, its real part is a nonpositive number `-ρ y`, not zero for some `y`, times
the squared modulus of the determinant of `y`, `e`, `f`. Then `S` is not exact. -/
@[blueprint "nl_not_exact_of_plane"]
theorem not_exact_of_plane (hF : F.form = ∑ i, X i ^ 3)
    (S : SmoothForm 𝓘(ℝ, Fin 4 → ℂ) F.Points ℂ (3 + 1)) (ρ : (Fin (2 + 1) → ℂ) → ℝ)
    (hρ : ∀ y, 0 ≤ ρ y) (y₁ : puncturedSpace (Fin (2 + 1) → ℂ)) (h₁ : 0 < ρ y₁)
    (h : ∀ (y : puncturedSpace (Fin (2 + 1) → ℂ)) (e f : Fin (2 + 1) → ℂ)
      (x : puncturedSpace (Fin (5 + 1) → ℂ)) (p : F.Points) (u : Fin (3 + 1) → Fin 4 → ℂ),
      (x : Fin (5 + 1) → ℂ) = emb((y : Fin (2 + 1) → ℂ)) → mkNonzero ℂ 5 x = F.toProjective p →
      (∀ j, mfderiv 𝓘(ℝ, Fin (5 + 1) → ℂ) 𝓘(ℝ, Fin 5 → ℂ) (mkNonzero ℂ 5) x
          (![emb(e), emb((Complex.I • e)), emb(f), emb((Complex.I • f))] j) =
        mfderiv 𝓘(ℝ, Fin 4 → ℂ) 𝓘(ℝ, Fin 5 → ℂ) F.toProjective p (u j)) →
      (S.val p u : ℂ).re = -(ρ y) * ‖complexDetForm (2 + 1) ![(y : Fin (2 + 1) → ℂ), e, f]‖ ^ 2)
    (η : SmoothForm 𝓘(ℝ, Fin 4 → ℂ) F.Points ℂ 3) : S.val ≠ mextDeriv η.val := by
  intro hS
  obtain ⟨k, hks, hk⟩ := F.exists_plane hF
  have hneg := integral_projectivePlane_neg
    (SmoothForm.mapCoeff Complex.reCLM (SmoothForm.mpullback k hks S)) ρ hρ y₁ h₁ (fun y e f => by
      obtain ⟨x, hx, hxp, hxe⟩ := hk y
      rw [SmoothForm.coe_mapCoeff, SmoothForm.coe_mpullback, RoughForm.mapCoeff_apply,
        mpullback_apply (I := 𝓘(ℝ, Fin 2 → ℂ)) (I' := 𝓘(ℝ, Fin 4 → ℂ))]
      refine h y e f x (k (mkNonzero ℂ 2 y)) _ hx hxp fun j => ?_
      fin_cases j
      · exact hxe e
      · exact hxe (Complex.I • e)
      · exact hxe f
      · exact hxe (Complex.I • f))
  have hzero : integralTopForm planeOrientation
      (SmoothForm.mapCoeff Complex.reCLM (SmoothForm.mpullback k hks S)).val = 0 := by
    have h1 : (SmoothForm.mapCoeff Complex.reCLM (SmoothForm.mpullback k hks S)).val =
        mextDeriv (SmoothForm.mapCoeff Complex.reCLM (SmoothForm.mpullback k hks η)).val := by
      rw [SmoothForm.coe_mapCoeff, SmoothForm.coe_mapCoeff, SmoothForm.coe_mpullback, hS,
        mpullback_mextDeriv (hks.of_le (by simp)) ((isSmoothBundleForm_def 1 η.val).mpr (η.contMDiff.of_le (by simp))),
        ← SmoothForm.coe_mpullback k hks η,
        mextDeriv_mapCoeff _ ((isSmoothForm_def 1 _).mpr
          ((SmoothForm.mpullback k hks η).contMDiff.of_le (by simp)))]
    rw [h1]
    exact integralTopForm_mextDeriv_eq_zero planeOrientation
      ((isSmoothForm_def 1 _).mpr
        ((SmoothForm.mapCoeff Complex.reCLM (SmoothForm.mpullback k hks η)).contMDiff.of_le (by simp)))
      (isClosed_tsupport _).isCompact
  exact absurd hzero hneg.ne

end SmoothCubicEquation

end HodgeAtoms
