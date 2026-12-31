module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.borel_stage_complex_geometry.stage_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability_public.borelUnit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection.api
import HodgeAtoms.Nodes.def.iritani.finite_borel_complex_gysin.stage_affine_section

public noncomputable section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

/-- Trivial ℂˣ-actions on compact complex manifolds have finite Borel stage complex
manifold structures. -/
theorem borelStageComplexManifolds_of_trivialAction (F : Type)
    [TopologicalSpace F] [T2Space F] [CompactSpace F]
    [MulAction ℂˣ F] [ContinuousSMul ℂˣ F] (d : ℕ)
    [ChartedSpace (Fin d → ℂ) F] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω F]
    (htriv : ∀ (t : ℂˣ) (x : F), t • x = x) :
    BorelStageComplexManifolds F d := by
  apply finiteBorelAtlasOfHolomorphicAction F d
  have h : (fun p : ℂ × F => borelUnit p.1 • p.2) = Prod.snd := by
    funext p
    exact htriv (borelUnit p.1) p.2
  rw [h]
  exact contMDiffOn_snd

/-- Stage maps send points with the same homogeneous coordinate and pointwise equal
underlying maps to the same point. -/
theorem borelApproximationMap_congr_of_apply {Y Y' : Type} [TopologicalSpace Y]
    [MulAction ℂˣ Y] [TopologicalSpace Y'] [MulAction ℂˣ Y']
    (f g : C(Y, Y'))
    (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y)
    (hg : ∀ (t : ℂˣ) (y : Y), g (t • y) = t • g y)
    (h : ∀ y, f y = g y) (k : ℕ) :
    borelApproximationMap f hf k = borelApproximationMap g hg k := by
  ext x
  induction x using TauCeti.BalancedProduct.ind with
  | h e y =>
    rw [borelApproximationMap_mk, borelApproximationMap_mk, h y]

/-- A stage map whose underlying map fixes every point is the identity. -/
theorem borelApproximationMap_eq_id_of_apply_eq {Y : Type} [TopologicalSpace Y]
    [MulAction ℂˣ Y] (f : C(Y, Y))
    (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y)
    (h : ∀ y, f y = y) (k : ℕ) :
    borelApproximationMap f hf k = 𝟙 (borelApproximation Y k) := by
  ext x
  induction x using TauCeti.BalancedProduct.ind with
  | h e y =>
    rw [borelApproximationMap_mk]
    change TauCeti.BalancedProduct.mk ℂˣ e (f y) =
      TauCeti.BalancedProduct.mk ℂˣ e y
    rw [h y]

/-- The finite-model projection of a trivial action is natural in an equivariant map
between trivial actions. -/
theorem finiteModelProjection_borelApproximationMap_apply {F F' : Type}
    [TopologicalSpace F] [TopologicalSpace F']
    [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    [MulAction ℂˣ F'] [ContinuousSMul ℂˣ F']
    (htrivF : ∀ (t : ℂˣ) (x : F), t • x = x)
    (htrivF' : ∀ (t : ℂˣ) (x : F'), t • x = x)
    (f : C(F, F')) (hf : ∀ (t : ℂˣ) (x : F), f (t • x) = t • f x) (s : ℕ)
    (x : borelApproximation F s) :
    finiteModelProjection F' htrivF' s (borelApproximationMap f hf s x) =
      f (finiteModelProjection F htrivF s x) := by
  induction x using TauCeti.BalancedProduct.ind with
  | h e y =>
    rw [borelApproximationMap_mk, finiteModelProjection_mk, finiteModelProjection_mk]

/-- The finite-model projection of a trivial action is holomorphic in the normalized
stage charts. -/
theorem contMDiff_finiteModelProjection_of_trivialAction
    {F : Type} [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    {d : ℕ} [ChartedSpace (Fin d → ℂ) F] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω F]
    (htriv : ∀ (t : ℂˣ) (y : F), t • y = y)
    (hF : BorelStageComplexManifolds F d) (s : ℕ) :
    letI := (hF s).choose_spec.choose_spec.choose
    letI := (hF s).choose_spec.choose_spec.choose_spec.1
    ContMDiff 𝓘(ℂ, Fin (d + s) → ℂ) 𝓘(ℂ, Fin d → ℂ) ω
      (finiteModelProjection F htriv s) := by
  letI := (hF s).choose_spec.choose_spec.choose
  letI := (hF s).choose_spec.choose_spec.choose_spec.1
  have htrivChart := (hF s).choose_spec.choose_spec.choose_spec.2
  let sy : Fin (s + 1) → (Fin s → ℂ) × F → borelApproximation F s := fun i p =>
    let v : Fin (s + 1) → ℂ := i.insertNth 1 p.1
    TauCeti.BalancedProduct.mk ℂˣ (E := {v : Fin (s + 1) → ℂ // v ≠ 0})
      ⟨v, by
        change v ≠ 0
        intro h0
        have hz := congrFun h0 i
        simp [v] at hz⟩ p.2
  have hsection (i : Fin (s + 1)) (p : (Fin s → ℂ) × F) :
      finiteModelProjection F htriv s (sy i p) = p.2 := by
    dsimp only [sy]
    exact finiteModelProjection_mk F htriv s _ p.2
  have hqCont (x : borelApproximation F s) :
      ContMDiffAt 𝓘(ℂ, Fin (d + s) → ℂ) 𝓘(ℂ, Fin d → ℂ) ω
        (finiteModelProjection F htriv s) x := by
    obtain ⟨i, p, hp⟩ := exists_borelAffineSection_eq F s x
    let syi : (Fin s → ℂ) × F → borelApproximation F s := sy i
    have hp' : syi p = x := hp
    let hy := htrivChart i p
    let inv := hy.localInverse
    have hsec : (fun z => finiteModelProjection F htriv s z) ∘ syi = Prod.snd := by
      funext r
      change finiteModelProjection F htriv s (sy i r) = r.2
      exact hsection i r
    have hinvSmooth : ContMDiffAt 𝓘(ℂ, Fin (d + s) → ℂ)
        (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ)) ω inv (syi p) :=
      hy.contMDiffAt_localInverse
    have hcompSmooth : ContMDiffAt 𝓘(ℂ, Fin (d + s) → ℂ)
        𝓘(ℂ, Fin d → ℂ) ω
        (((fun z => finiteModelProjection F htriv s z) ∘ syi) ∘ inv) (syi p) := by
      have hsecAt : ContMDiffAt
          (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
          𝓘(ℂ, Fin d → ℂ) ω
          ((fun z => finiteModelProjection F htriv s z) ∘ syi) (inv (syi p)) := by
        simpa [syi, hsec] using contMDiff_snd.contMDiffAt
      exact ContMDiffAt.comp (syi p) hsecAt hinvSmooth
    have hright : (syi ∘ inv) =ᶠ[nhds (syi p)] id := by
      change ((sy i) ∘ inv) =ᶠ[nhds (sy i p)] id
      exact hy.localInverse_eventuallyEq_right
    have heqInv : (((fun z => finiteModelProjection F htriv s z) ∘ syi) ∘ inv)
        =ᶠ[nhds (syi p)] (fun z => finiteModelProjection F htriv s z) := by
      filter_upwards [hright] with z hz
      change finiteModelProjection F htriv s (syi (inv z)) =
        finiteModelProjection F htriv s z
      exact congrArg _ hz
    have hqAt0 : ContMDiffAt 𝓘(ℂ, Fin (d + s) → ℂ) 𝓘(ℂ, Fin d → ℂ) ω
        (finiteModelProjection F htriv s) (syi p) :=
      hcompSmooth.congr_of_eventuallyEq heqInv.symm
    have hqAt : ContMDiffAt 𝓘(ℂ, Fin (d + s) → ℂ) 𝓘(ℂ, Fin d → ℂ) ω
        (finiteModelProjection F htriv s) x := by
      rw [← hp']
      exact hqAt0
    exact hqAt
  intro x
  exact hqCont x

end HodgeAtoms
