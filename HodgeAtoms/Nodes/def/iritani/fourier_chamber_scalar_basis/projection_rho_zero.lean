module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.projection

public section

namespace HodgeAtoms

/-- The second-map conclusion of `fourier_chamber_frame_scalar_linear` at shift zero, with the
second map and its frame elements taken in the unshifted pieces. -/
@[blueprint "fourier_chamber_frame_scalar_linear_rho_zero"]
theorem fourierChamberFrame_scalar_linear_rho_zero
    {F F' : Type} [TopologicalSpace F] [TopologicalSpace F'] {K : ℕ} {L J : Type}
    [AddCommGroup L] [LinearOrder J] (C : AddSubmonoid L) (s q : L)
    (hs : s ∈ C) (hq : q ∈ C) (hs0 : s ≠ 0) (hq0 : q ≠ 0)
    (e : L →+ ℝ) (he : ∀ l, l ∈ C → l ≠ 0 → 0 < e l)
    (hfin : ∀ t : ℝ, {l | l ∈ C ∧ e l < t}.Finite)
    (weight : L →+ ℤ) (theta : J → ℤ)
    (beta : Module.Basis (Fin K) ℂ (OrdinaryCohomologyRing F ℂ)) (deg : Fin K → ℕ)
    (hbeta : ∀ i n, n ≠ deg i → (beta i) n = 0)
    (a : ∀ i, fourierTargetPositivePiece F L J (fun l => l.1 ∈ C ∧ l.2 = 0)
      (fun l => weight l.1) theta ((deg i : ℤ)))
    (ha0 : ∀ i, (a i).val (0, 0) 0 = Polynomial.C (beta i))
    (E : AddSubmonoid L) (weight' : (L × ℤ) →+ ℤ) (lam : L →+ L × ℤ)
    (hlam : ∀ l, weight' (lam l) = weight l)
    (hE : ∀ (l : L) (B : ℤ), {d | d ∈ C ∧ weight d ≤ B ∧ l - (lam d).1 ∈ E}.Finite)
    (a' : ∀ i, fourierTargetPositivePiece F' L J (fun l => l.1 ∈ E) weight' theta
      ((deg i : ℤ)))
    {U : ℤ → Type} [∀ w, AddCommGroup (U w)] [∀ w, Module ℂ (U w)]
    (φ : ∀ w, U w →ₗ[ℂ] fourierTargetPositivePiece F L J (fun l => l.1 ∈ C ∧ l.2 = 0)
      (fun l => weight l.1) theta w)
    (φ' : ∀ w, U w →ₗ[ℂ] fourierTargetPositivePiece F' L J (fun l => l.1 ∈ E) weight' theta w)
    (happ : ∀ (w : ℤ) (x : U w) (l : L) (m : J →₀ ℕ) (k₀ : ℕ), ∃ k, k₀ ≤ k ∧
      ∃ (y : U w) (c : Fin K → L → (J →₀ ℕ) → Polynomial ℂ)
        (value : Fin K → (L × ℤ) → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing F ℂ))
        (value' : Fin K → (L × ℤ) → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing F' ℂ)),
        (∀ i, FourierChamberScalarWeight (C : Set L) weight theta (w - deg i) (c i) ∧
          (∃ scalar : (L × ℤ) → (J →₀ ℕ) → Polynomial ℂ,
            FourierCoefficientReindex (fun l : L => (l, (0 : ℤ))) (c i) scalar ∧
            FourierChamberScalarAction (H := OrdinaryCohomologyRing F ℂ) theta scalar
              (a i).val (value i)) ∧
          ∃ scalar : (L × ℤ) → (J →₀ ℕ) → Polynomial ℂ,
            FourierCoefficientReindex (fun l : L => lam l) (c i) scalar ∧
            FourierChamberScalarAction (H := OrdinaryCohomologyRing F' ℂ) theta scalar
              (a' i).val (value' i)) ∧
        (φ w y).val = ∑ i, value i ∧ (φ' w y).val = ∑ i, value' i ∧
        (∀ (l' : L) (m' : J →₀ ℕ), (∀ i j : ℕ, k ≤ i + j → l' - (i • s + j • q) ∉ C) →
          (φ w x).val (l', 0) m' = (φ w y).val (l', 0) m') ∧
        ∀ κ : ℤ, (φ' w x).val (l, κ) m = (φ' w y).val (l, κ) m)
    (u : ℤ) (c : L → (J →₀ ℕ) → Polynomial ℂ)
    (hc : FourierChamberScalarWeight (C : Set L) weight theta u c) :
    ∃ c₀ c₁ : (L × ℤ) → (J →₀ ℕ) → Polynomial ℂ,
      FourierCoefficientReindex (fun l : L => (l, (0 : ℤ))) c c₀ ∧
      FourierCoefficientReindex (fun l : L => lam l) c c₁ ∧
      ∀ (w : ℤ) (x : U w) (y : U (u + w)),
        FourierChamberScalarAction (H := OrdinaryCohomologyRing F ℂ) theta c₀
          (φ w x).val (φ (u + w) y).val →
        FourierChamberScalarAction (H := OrdinaryCohomologyRing F' ℂ) theta c₁
          (φ' w x).val (φ' (u + w) y).val := by
  have hpiece : ∀ w : ℤ, fourierTargetPositivePiece F' L J (fun l => l.1 ∈ E) weight' theta (w - 0)
      = fourierTargetPositivePiece F' L J (fun l => l.1 ∈ E) weight' theta w :=
    fun w => by rw [sub_zero]
  let castEquiv : ∀ w : ℤ,
      fourierTargetPositivePiece F' L J (fun l => l.1 ∈ E) weight' theta w ≃ₗ[ℂ]
        fourierTargetPositivePiece F' L J (fun l => l.1 ∈ E) weight' theta (w - 0) :=
    fun w =>
      { toFun := fun z => ⟨z.1, by rw [hpiece w]; exact z.2⟩
        map_add' := fun z₁ z₂ => Subtype.ext rfl
        map_smul' := fun c z => Subtype.ext rfl
        invFun := fun z => ⟨z.1, by rw [← hpiece w]; exact z.2⟩
        left_inv := fun z => Subtype.ext rfl
        right_inv := fun z => Subtype.ext rfl }
  have hv : ∀ (w : ℤ) (z : fourierTargetPositivePiece F' L J (fun l => l.1 ∈ E) weight' theta w),
      (castEquiv w z).val = z.val := fun w z => rfl
  obtain ⟨c₀, c₁, hc₀, hc₁, hact⟩ := fourierChamberFrame_scalar_linear C s q hs hq hs0 hq0
    e he hfin weight theta beta deg hbeta a ha0 E weight' lam hlam hE 0
    (fun i => castEquiv _ (a' i)) φ
    (fun w => (castEquiv w).toLinearMap.comp (φ' w))
    (by
      intro w x l m k₀
      obtain ⟨k, hk, y, c, value, value', hci, hφ, hφ', hagree, hκ⟩ := happ w x l m k₀
      refine ⟨k, hk, y, c, value, value', hci, hφ, ?_, hagree, ?_⟩
      · show (((castEquiv w).toLinearMap.comp (φ' w)) y).val = _
        rw [LinearMap.comp_apply]
        show (castEquiv w (φ' w y)).val = _
        rw [hv]
        exact hφ'
      · intro κ
        show (((castEquiv w).toLinearMap.comp (φ' w)) x).val (l, κ) m =
          (((castEquiv w).toLinearMap.comp (φ' w)) y).val (l, κ) m
        rw [LinearMap.comp_apply, LinearMap.comp_apply]
        show (castEquiv w (φ' w x)).val (l, κ) m = (castEquiv w (φ' w y)).val (l, κ) m
        rw [hv, hv]
        exact hκ κ)
    u c hc
  refine ⟨c₀, c₁, hc₀, hc₁, fun w x y hxy => ?_⟩
  have h := hact w x y hxy
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, hv] using h

end HodgeAtoms
