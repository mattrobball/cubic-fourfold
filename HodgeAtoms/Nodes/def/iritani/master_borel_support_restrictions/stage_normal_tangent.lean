module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.SmoothEmbedding
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.stage_hNormal

public section

open CategoryTheory Manifold Bundle
open scoped Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

/-- **Fixed-point normal injectivity in product charts.** Let `f : Y → Z` be a holomorphic
equivariant map between complex manifolds, fix a point `y` of `Y`, and let `sy`, `sz` be
product charts on the finite Borel stages of `Y` and `Z` in which the stage map `stage`
intertwines `f` with `id × f`. If the chart differential of `stage` at `y` applied to a
vector with zero stage-coordinate part is tangent to the stage image, then that vector lies
in the range of the differential of `f` at `y`. -/
theorem stage_tangent_of_fixed_charts
    {Y Z A B : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace A] [TopologicalSpace B]
    {d e a b s : ℕ} [ChartedSpace (Fin d → ℂ) Y] [ChartedSpace (Fin e → ℂ) Z]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω Y] [IsManifold 𝓘(ℂ, Fin e → ℂ) ω Z]
    [ChartedSpace (Fin a → ℂ) A] [ChartedSpace (Fin b → ℂ) B]
    [IsManifold 𝓘(ℂ, Fin a → ℂ) ω A] [IsManifold 𝓘(ℂ, Fin b → ℂ) ω B]
    (f : C(Y, Z))
    (hfol : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) ω f)
    (stage : A → B)
    (hstage : ContMDiff 𝓘(ℂ, Fin a → ℂ) 𝓘(ℂ, Fin b → ℂ) ω stage)
    (sy : (Fin s → ℂ) × Y → A) (sz : (Fin s → ℂ) × Z → B)
    (hsy : IsLocalDiffeomorph
      (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ)) 𝓘(ℂ, Fin a → ℂ) ω sy)
    (hsz : IsLocalDiffeomorph
      (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) 𝓘(ℂ, Fin b → ℂ) ω sz)
    (hsec : stage ∘ sy =
      sz ∘ Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) f)
    (y : Y)
    (w : Fin s → ℂ)
    (v : TangentSpace (𝓘(ℂ, Fin e → ℂ)) (f y))
    (hv : ∃ x : TangentSpace (𝓘(ℂ, Fin a → ℂ)) (sy (w, y)),
      mfderiv 𝓘(ℂ, Fin a → ℂ) 𝓘(ℂ, Fin b → ℂ) stage (sy (w, y)) x =
        mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) 𝓘(ℂ, Fin b → ℂ)
          sz (w, f y) (0, v)) :
    ∃ u : TangentSpace (𝓘(ℂ, Fin d → ℂ)) y,
      mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) f y u = v := by
  obtain ⟨x, hx⟩ := hv
  have hsy0 : IsLocalDiffeomorphAt
      (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ)) 𝓘(ℂ, Fin a → ℂ) ω sy (w, y) :=
    hsy (w, y)
  have hsz0 : IsLocalDiffeomorphAt
      (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) 𝓘(ℂ, Fin b → ℂ) ω sz (w, f y) :=
    hsz (w, f y)
  obtain ⟨eY, heY⟩ := exists_mfderiv_equiv_of_isLocalDiffeomorphAt hsy0
  obtain ⟨eZ, heZ⟩ := exists_mfderiv_equiv_of_isLocalDiffeomorphAt hsz0
  let q : TangentSpace (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ)) (w, y) :=
    eY.symm x
  have hq : mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ)) 𝓘(ℂ, Fin a → ℂ)
      sy (w, y) q = x := by
    rw [← heY]
    exact eY.apply_symm_apply x
  have hn0 : (ω : ℕ∞ω) ≠ 0 := by simp
  have hd1 := mfderiv_comp (x := (w, y))
    (g := stage) (f := sy)
    (hstage.mdifferentiableAt hn0) (hsy0.contMDiffAt.mdifferentiableAt hn0)
  have hd2 := mfderiv_prodMap_id_eq f hfol (s := s) w y
  have hdm : mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ)) 𝓘(ℂ, Fin b → ℂ)
        (stage ∘ sy) (w, y) =
      mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ)) 𝓘(ℂ, Fin b → ℂ)
        (sz ∘ Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) f) (w, y) := by
    rw [hsec]
  have hopen : mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) 𝓘(ℂ, Fin b → ℂ)
      sz (w, f y) (0, v) =
    mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) 𝓘(ℂ, Fin b → ℂ)
      sz (w, f y) (q.1, mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) f y q.2) := by
    have h1 : mfderiv 𝓘(ℂ, Fin a → ℂ) 𝓘(ℂ, Fin b → ℂ)
        stage (sy (w, y)) x =
        mfderiv 𝓘(ℂ, Fin a → ℂ) 𝓘(ℂ, Fin b → ℂ)
          stage (sy (w, y)) (mfderiv
            (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ)) 𝓘(ℂ, Fin a → ℂ)
            sy (w, y) q) := by rw [hq]
    have h2 : mfderiv 𝓘(ℂ, Fin a → ℂ) 𝓘(ℂ, Fin b → ℂ)
        stage (sy (w, y)) (mfderiv
          (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ)) 𝓘(ℂ, Fin a → ℂ)
          sy (w, y) q) =
        (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ)) 𝓘(ℂ, Fin b → ℂ)
          (stage ∘ sy) (w, y)) q := by
      rw [hd1]
      rfl
    have h3 : (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ)) 𝓘(ℂ, Fin b → ℂ)
          (stage ∘ sy) (w, y)) q =
        (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ)) 𝓘(ℂ, Fin b → ℂ)
          (sz ∘ Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) f) (w, y)) q := by
      rw [hdm]
      rfl
    have h4 : (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ)) 𝓘(ℂ, Fin b → ℂ)
          (sz ∘ Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) f) (w, y)) q =
        mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) 𝓘(ℂ, Fin b → ℂ)
          sz (w, f y)
          (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
            (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
            (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) f) (w, y) q) := by
      have hcomp := mfderiv_comp (x := (w, y))
        (g := sz) (f := Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) f)
        (hsz0.contMDiffAt.mdifferentiableAt hn0)
        ((ContMDiff.prodMap contMDiff_id hfol).mdifferentiableAt hn0)
      change (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ)) 𝓘(ℂ, Fin b → ℂ)
          (sz ∘ Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) f) (w, y)) q = _
      rw [hcomp]
      rfl
    have h5 : mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) 𝓘(ℂ, Fin b → ℂ)
        sz (w, f y)
        (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
          (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
          (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) f) (w, y) q) =
        mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) 𝓘(ℂ, Fin b → ℂ)
          sz (w, f y) (q.1, mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) f y q.2) := by
      rw [hd2]
      rfl
    exact hx.symm.trans (h1.trans (h2.trans (h3.trans (h4.trans h5))))
  have hpair : (0, v) = (q.1, mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) f y q.2) := by
    apply eZ.injective
    change eZ.toContinuousLinearMap (0, v) =
      eZ.toContinuousLinearMap (q.1, mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) f y q.2)
    rw [heZ]
    exact hopen
  exact ⟨q.2, (Prod.ext_iff.mp hpair).2.symm⟩

end HodgeAtoms
