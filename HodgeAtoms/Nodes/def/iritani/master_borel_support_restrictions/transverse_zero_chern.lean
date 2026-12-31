module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClass
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.transverse_weight
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.section_restriction
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.lambda_power

public section

open CategoryTheory Bundle
open scoped Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

/-- **Restriction of the equivariant first Chern class to a transverse zero locus of weight `-1`.**
Let `j : X → Y` be an injective immersion of a space with trivial `ℂˣ`-action into the fixed points,
`σ` an invariant section of an equivariant line bundle vanishing transversally along `j`, and `w` a
holomorphic function near `j X` of weight `-1` vanishing to first order along `j X`. Then
`j^* c₁^T(L) = -λ` in the Borel cohomology ring. -/
theorem borelRestriction_chern_eq_neg_lambda_of_transverse_zero {n : ℕ} {X Y : Type}
    [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X] [MulAction ℂˣ X] [ContinuousSMul ℂˣ X]
    [TopologicalSpace Y] [ChartedSpace (Fin (n + 1) → ℂ) Y]
    [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (htriv : ∀ (t : ℂˣ) (x : X), t • x = x)
    (j : C(X, Y)) (hj : ∀ (t : ℂˣ) (x : X), j (t • x) = t • j x)
    (hjd : ∀ x, MDifferentiableAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) j x)
    (hjinj : ∀ x, Function.Injective (mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) j x))
    (L : Y → Type) [∀ y, AddCommGroup (L y)] [∀ y, Module ℂ (L y)]
    [∀ y, TopologicalSpace (L y)] [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L]
    [VectorBundle ℂ ℂ L] (ρ : ∀ (t : ℂˣ) (y : Y), L y →L[ℂ] L (t • y))
    (h₁ : ∀ (y : Y) (v : L y), (⟨(1 : ℂˣ) • y, ρ 1 y v⟩ : TotalSpace ℂ L) = ⟨y, v⟩)
    (hₘ : ∀ (s t : ℂˣ) (y : Y) (v : L y),
      (⟨(s * t) • y, ρ (s * t) y v⟩ : TotalSpace ℂ L) =
        ⟨s • t • y, ρ s (t • y) (ρ t y v)⟩)
    (hc : Continuous (fun p : ℂˣ × TotalSpace ℂ L =>
      (⟨p.1 • p.2.1, ρ p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ L)))
    (σ : ∀ y, L y)
    (hσ : ∀ y₀, ContMDiffOn 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ) ω
      (fun z => (trivializationAt ℂ L y₀ ⟨z, σ z⟩).2) (trivializationAt ℂ L y₀).baseSet ∧
      ∀ z ∈ (trivializationAt ℂ L y₀).baseSet, σ z = 0 →
        mfderiv 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ)
          (fun z => (trivializationAt ℂ L y₀ ⟨z, σ z⟩).2) z ≠ 0)
    (hσ0 : ∀ x, σ (j x) = 0)
    (hinv : ∀ (t : ℂˣ) (y : Y), ρ t y (σ y) = σ (t • y))
    (hw : ∃ (w : Y → ℂ) (U : Set Y), IsOpen U ∧ (∀ x, j x ∈ U) ∧
      ContMDiffOn 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ) ω w U ∧ (∀ x, w (j x) = 0) ∧
      (∀ x, mfderiv 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ) w (j x) ≠ 0) ∧
      (∀ (t : ℂˣ) (y : Y), y ∈ U → w (t • y) = ((t : ℂ)⁻¹) * w y) ∧
      ∀ (t : ℂˣ) (y : Y), MDifferentiableAt 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ)
        (fun y => t • y) y) :
    DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) X k : Type)) 2
        ((borelRestriction (ModuleCat.of ℂ ℂ) j hj 2).hom
          (equivariantFirstChernClass Y L ρ h₁ hₘ hc)) =
      -borelLambda X ℂ := by
  obtain ⟨w, U, hU, hjU, hwc, hw0, hwd, hwt, hm⟩ := hw
  have hfix : ∀ (t : ℂˣ) x, t • j x = j x := fun t x => by rw [← hj, htriv]
  obtain ⟨τ, hτc, hτ0, hτ⟩ := exists_weight_neg_one_section_of_transverse_zero (n := n)
    j hjd hjinj L σ (fun y₀ => (hσ y₀).1)
    (fun x => (hσ (j x)).2 _ (FiberBundle.mem_baseSet_trivializationAt' _) (hσ0 x))
    hσ0 w U hU hjU hwc hw0 hwd ρ hc hfix (fun t x => hm t (j x)) hwt hinv j.continuous
  have hres := borelRestriction_chern_eq_neg_lambda_of_section htriv j hj L ρ h₁ hₘ hc
    τ hτc hτ0 hτ
  refine (congrArg (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) X k : Type)) 2)
    hres).trans ?_
  rw [map_neg]
  refine congrArg Neg.neg ?_
  obtain ⟨z, hz⟩ := borelLambda_pow_eq_of X 1
  rw [pow_one] at hz
  have hz' : borelLambda X ℂ =
      DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) X k : Type)) 2 z := hz
  rw [hz']
  refine congrArg (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) X k : Type)) 2) ?_
  rw [← DirectSum.lof_eq_of ℂ, DirectSum.component.lof_self]

end HodgeAtoms
