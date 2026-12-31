module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.SmoothEmbedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology.api

public section

open CategoryTheory Manifold Bundle
open scoped Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

local notation "affineSection" => fun (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (s : ℕ) (i : Fin (s + 1)) (p : (Fin s → ℂ) × Y) =>
  let v : Fin (s + 1) → ℂ := i.insertNth 1 p.1
  (TauCeti.BalancedProduct.mk ℂˣ (E := {v : Fin (s + 1) → ℂ // v ≠ 0})
    ⟨v, by
      change v ≠ 0
      intro h
      have hz := congrFun h i
      simp [v] at hz⟩ p.2 : borelApproximation Y s)

theorem exists_borelAffineSection_eq (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (s : ℕ) (x : borelApproximation Y s) :
    ∃ i p, affineSection Y s i p = x := by
  change ∃ i p, affineSection Y s i p = x
  refine Quotient.inductionOn x ?_
  rintro ⟨v, y⟩
  have hv : v.1 ≠ (0 : Fin (s + 1) → ℂ) := v.2
  obtain ⟨i, hi⟩ : ∃ i : Fin (s + 1), v.1 i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  let u : ℂˣ := Units.mk0 (v.1 i) hi
  let t : ℂˣ := u⁻¹
  let v' : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) := t • v
  let w : Fin (s + 1) → ℂ := v'.1
  let c : Fin s → ℂ := fun j => w (i.succAbove j)
  let ins : Fin (s + 1) → ℂ :=
    Fin.insertNth (α := fun _ : Fin (s + 1) => ℂ) i 1 c
  have hwi : w i = 1 := by
    change (v.1 i)⁻¹ * v.1 i = 1
    exact inv_mul_cancel₀ hi
  have hvec : ins = w := by
    funext j
    have hi' : ins i = w i := by
      simp [ins, hwi]
    have hsucc : ∀ j, ins (i.succAbove j) = w (i.succAbove j) := by
      intro j
      simp [ins, c]
    exact Fin.succAboveCases i hi' hsucc j
  have hv' : (⟨ins, by
      change ins ≠ 0
      intro h
      have hi0 := congrFun h i
      simp [ins] at hi0⟩ : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) = v' := by
    apply Subtype.ext
    exact hvec
  refine ⟨i, (c, t • y), ?_⟩
  change TauCeti.BalancedProduct.mk ℂˣ
      (⟨ins, by
        change ins ≠ 0
        intro h
        have hi0 := congrFun h i
        simp [ins] at hi0⟩ : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) (t • y) =
    TauCeti.BalancedProduct.mk ℂˣ v y
  rw [hv']
  calc
    _ = TauCeti.BalancedProduct.mk ℂˣ v (t⁻¹ • (t • y)) :=
      TauCeti.BalancedProduct.mk_smul_left t v (t • y)
    _ = _ := by simp

/-- The finite Borel stage map induced by a holomorphic equivariant map is holomorphic
in normalized product charts. -/
theorem contMDiff_borelApproximationMap_stage_of_contMDiff
    {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [MulAction ℂˣ Y] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Y] [ContinuousSMul ℂˣ Z]
    {d e a b : ℕ} [ChartedSpace (Fin d → ℂ) Y] [ChartedSpace (Fin e → ℂ) Z]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω Y] [IsManifold 𝓘(ℂ, Fin e → ℂ) ω Z]
    (f : C(Y, Z)) (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y)
    (hfol : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) ω f) (s : ℕ)
    [ChartedSpace (Fin a → ℂ) (borelApproximation Y s)]
    [ChartedSpace (Fin b → ℂ) (borelApproximation Z s)]
    [IsManifold 𝓘(ℂ, Fin a → ℂ) ω (borelApproximation Y s)]
    [IsManifold 𝓘(ℂ, Fin b → ℂ) ω (borelApproximation Z s)]
    (hY : ∀ i : Fin (s + 1),
      IsLocalDiffeomorph (N := borelApproximation Y s)
        (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
        𝓘(ℂ, Fin a → ℂ) ω (affineSection Y s i))
    (hZ : ∀ i : Fin (s + 1),
      IsLocalDiffeomorph (N := borelApproximation Z s)
        (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
        𝓘(ℂ, Fin b → ℂ) ω (affineSection Z s i)) :
    ContMDiff 𝓘(ℂ, Fin a → ℂ) 𝓘(ℂ, Fin b → ℂ) ω (borelApproximationMap f hf s) := by
  have hsection (i : Fin (s + 1)) (p : (Fin s → ℂ) × Y) :
      borelApproximationMap f hf s (affineSection Y s i p) =
        affineSection Z s i (p.1, f p.2) := by
    dsimp only
    exact borelApproximationMap_mk f hf s _ p.2
  have hqCont (x : borelApproximation Y s) :
      ContMDiffAt 𝓘(ℂ, Fin a → ℂ) 𝓘(ℂ, Fin b → ℂ) ω
        (borelApproximationMap f hf s) x := by
    obtain ⟨i, p, hp⟩ := exists_borelAffineSection_eq Y s x
    let sy : (Fin s → ℂ) × Y → borelApproximation Y s := affineSection Y s i
    let sz : (Fin s → ℂ) × Z → borelApproximation Z s := affineSection Z s i
    let hy := hY i p
    let x0 := sy p
    let inv := hy.localInverse
    have hsec : (fun x => borelApproximationMap f hf s x) ∘ sy =
        sz ∘ Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) f := by
      funext r
      change borelApproximationMap f hf s (affineSection Y s i r) =
        affineSection Z s i (r.1, f r.2)
      exact hsection i r
    have hinvSmooth : ContMDiffAt 𝓘(ℂ, Fin a → ℂ)
        (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ)) ω inv x0 :=
      hy.contMDiffAt_localInverse
    have hcompSmooth : ContMDiffAt 𝓘(ℂ, Fin a → ℂ)
        𝓘(ℂ, Fin b → ℂ) ω
        (((fun x => borelApproximationMap f hf s x) ∘ sy) ∘ inv) x0 := by
      have hsecAt : ContMDiffAt
          (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
          𝓘(ℂ, Fin b → ℂ) ω
          ((fun x => borelApproximationMap f hf s x) ∘ sy) (inv x0) := by
        have h1 : ContMDiff (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
            (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) ω
            (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) f) :=
          ContMDiff.prodMap contMDiff_id hfol
        have h2 : ContMDiff (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
            𝓘(ℂ, Fin b → ℂ) ω sz := (hZ i).contMDiff
        simpa [sy, hsec] using (h2.comp h1).contMDiffAt
      exact ContMDiffAt.comp x0 hsecAt hinvSmooth
    have heqInv : (((fun x => borelApproximationMap f hf s x) ∘ sy) ∘ inv) =ᶠ[nhds x0]
        (fun x => borelApproximationMap f hf s x) := by
      filter_upwards [hy.localInverse_eventuallyEq_right] with z hz
      change borelApproximationMap f hf s (sy (inv z)) =
        borelApproximationMap f hf s z
      exact congrArg _ hz
    have hqAt := hcompSmooth.congr_of_eventuallyEq heqInv.symm
    simpa [x0, sy, hp] using hqAt
  intro x
  exact hqCont x

end HodgeAtoms
