module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.projective_subdivision
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.projective_realization.exponents.linear_form
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Restriction of the exponent sets to a face

The set of exponents over a cell `c` restricts to the set of exponents over a face `d` of `c`:
restriction lands inside by evaluating on vectors supported on the face, and every exponent over
`d` extends to `c` by a sufficiently large constant value on the remaining rays.
-/

public section

namespace HodgeAtoms

open Filter

universe u

/-- The exponents over a cell dominate `N` times `-ψ` exactly when their restrictions to a face
dominate `N` times `-ψ` there. -/
theorem face_restrict_image {K : ConeComplex.{u}} {Δ : K.Subdivision}
    (ψ : ∀ c : K.Cell, (K.rays c → ℝ) → ℝ)
    (m : ∀ (c : K.Cell) (σ : PointedCone ℝ (K.rays c → ℝ)), σ ∈ (Δ.fan c).cones →
      (K.rays c → ℝ) →ₗ[ℝ] ℝ)
    (hface : ∀ (c d : K.Cell) (h : K.rays d ⊆ K.rays c), K.faceLE d c →
      ∀ v : K.rays c → ℝ, 0 ≤ v → (∀ r : K.rays c, r.1 ∉ K.rays d → v r = 0) →
        ψ c v = ψ d (LinearMap.funLeft ℝ ℝ (Set.inclusion h) v))
    (hm : ∀ (c : K.Cell) (σ : PointedCone ℝ (K.rays c → ℝ)) (hσ : σ ∈ (Δ.fan c).cones)
      (v : K.rays c → ℝ), 0 ≤ v →
        -ψ c v ≤ (-m c σ hσ) v ∧ ((-m c σ hσ) v = -ψ c v ↔ v ∈ σ))
    (N : ℕ) [∀ c : K.Cell, Fintype (K.rays c)]
    (c d : K.Cell) (h : K.rays d ⊆ K.rays c) (hdc : K.faceLE d c) :
    (fun a r => a (Set.inclusion h r)) ''
        {a : K.rays c → ℕ | ∀ v : K.rays c → ℝ, 0 ≤ v →
          (N : ℝ) * (-ψ c v) ≤ ∑ r, (a r : ℝ) * v r} =
      {a : K.rays d → ℕ | ∀ v : K.rays d → ℝ, 0 ≤ v →
          (N : ℝ) * (-ψ d v) ≤ ∑ r, (a r : ℝ) * v r} := by
  classical
  ext a'
  constructor
  · rintro ⟨a, ha, rfl⟩
    intro v hv
    have hv0ext : (0 : K.rays c → ℝ) ≤
        fun r => if hr : r.1 ∈ K.rays d then v ⟨r.1, hr⟩ else 0 := by
      intro r
      show (0 : ℝ) ≤ (if hr : r.1 ∈ K.rays d then v ⟨r.1, hr⟩ else 0)
      by_cases hr : r.1 ∈ K.rays d
      · rw [dite_eq_left hr]
        exact hv ⟨r.1, hr⟩
      · rw [dite_eq_right hr]
    have hsupp : ∀ r : K.rays c, r.1 ∉ K.rays d →
        (fun r => if hr : r.1 ∈ K.rays d then v ⟨r.1, hr⟩ else 0) r = 0 :=
      fun r hr => dite_eq_right hr
    have hfun : LinearMap.funLeft ℝ ℝ (Set.inclusion h)
        (fun r => if hr : r.1 ∈ K.rays d then v ⟨r.1, hr⟩ else 0) = v := by
      funext r
      show (if hr : r.1 ∈ K.rays d then v ⟨r.1, hr⟩ else 0) = v r
      rw [dite_eq_left r.2]
    have hψ : ψ c (fun r => if hr : r.1 ∈ K.rays d then v ⟨r.1, hr⟩ else 0) = ψ d v := by
      rw [hface c d h hdc _ hv0ext hsupp, hfun]
    have hsum : ∑ r, (a (Set.inclusion h r) : ℝ) * v r =
        ∑ r, (a r : ℝ) * (fun r => if hr : r.1 ∈ K.rays d then v ⟨r.1, hr⟩ else 0) r :=
      Fintype.sum_of_injective (Set.inclusion h) (Set.inclusion_injective h) _ _
        (fun r hr => by
          rw [hsupp r (fun hrd => hr ⟨⟨r.1, hrd⟩, rfl⟩)]
          simp)
        (fun r => by
          show (a (Set.inclusion h r) : ℝ) * v r =
            (a (Set.inclusion h r) : ℝ) *
              (if hr : r.1 ∈ K.rays d then v ⟨r.1, hr⟩ else 0)
          rw [dite_eq_left r.2])
    have hle := ha _ hv0ext
    rw [hψ, ← hsum] at hle
    exact hle
  · intro ha'
    haveI : Fintype (Δ.fan c).cones := (Δ.fan c).finite_cones.fintype
    have hevM : ∀ᶠ M : ℕ in atTop, ∀ (τ : (Δ.fan c).cones) (r : K.rays c),
        (N : ℝ) * (-m c τ.1 τ.2) (Pi.single r 1) ≤ (M : ℝ) := by
      refine Filter.eventually_all.2 fun τ => Filter.eventually_all.2 fun r => ?_
      exact tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
    obtain ⟨M, hM⟩ := hevM.exists
    refine ⟨fun r => if hr : r.1 ∈ K.rays d then a' ⟨r.1, hr⟩ else M, ?_, ?_⟩
    · intro v hv
      have hv'def : ∀ r : K.rays c, (fun r => if r.1 ∈ K.rays d then v r else 0) r =
          if r.1 ∈ K.rays d then v r else 0 := fun r => rfl
      have hv''def : ∀ r : K.rays c, (fun r => if r.1 ∈ K.rays d then 0 else v r) r =
          if r.1 ∈ K.rays d then 0 else v r := fun r => rfl
      have hv'0 : (0 : K.rays c → ℝ) ≤ fun r => if r.1 ∈ K.rays d then v r else 0 := by
        intro r
        show (0 : ℝ) ≤ (if r.1 ∈ K.rays d then v r else 0)
        by_cases hr : r.1 ∈ K.rays d
        · rw [ite_eq_left hr]
          exact hv r
        · rw [ite_eq_right hr]
      have hsupp' : ∀ r : K.rays c, r.1 ∉ K.rays d →
          (fun r => if r.1 ∈ K.rays d then v r else 0) r = 0 := by
        intro r hr
        rw [hv'def, ite_eq_right hr]
      have hfun' : LinearMap.funLeft ℝ ℝ (Set.inclusion h)
          (fun r => if r.1 ∈ K.rays d then v r else 0) =
          LinearMap.funLeft ℝ ℝ (Set.inclusion h) v := by
        funext r
        show (if r.1 ∈ K.rays d then v (Set.inclusion h r) else 0) =
          v (Set.inclusion h r)
        rw [ite_eq_left r.2]
      have hψ' : ψ c (fun r => if r.1 ∈ K.rays d then v r else 0) =
          ψ d (LinearMap.funLeft ℝ ℝ (Set.inclusion h) v) := by
        rw [hface c d h hdc _ hv'0 hsupp', hfun']
      have hsplit : ∀ r : K.rays c,
          ((fun r => if hr : r.1 ∈ K.rays d then a' ⟨r.1, hr⟩ else M) r : ℝ) * v r =
            ((fun r => if hr : r.1 ∈ K.rays d then a' ⟨r.1, hr⟩ else M) r : ℝ) *
                (fun r => if r.1 ∈ K.rays d then v r else 0) r +
              ((fun r => if hr : r.1 ∈ K.rays d then a' ⟨r.1, hr⟩ else M) r : ℝ) *
                (fun r => if r.1 ∈ K.rays d then 0 else v r) r := by
        intro r
        show ((if hr : r.1 ∈ K.rays d then a' ⟨r.1, hr⟩ else M : ℕ) : ℝ) * v r =
          ((if hr : r.1 ∈ K.rays d then a' ⟨r.1, hr⟩ else M : ℕ) : ℝ) *
              (if r.1 ∈ K.rays d then v r else 0) +
            ((if hr : r.1 ∈ K.rays d then a' ⟨r.1, hr⟩ else M : ℕ) : ℝ) *
              (if r.1 ∈ K.rays d then 0 else v r)
        by_cases hr : r.1 ∈ K.rays d
        · rw [dite_eq_left hr, ite_eq_left hr, ite_eq_left hr]
          simp
        · rw [dite_eq_right hr, ite_eq_right hr, ite_eq_right hr]
          simp
      have hv'supp : (fun r => if r.1 ∈ K.rays d then v r else 0) ∈ (Δ.fan c).support := by
        rw [Δ.support_eq c]
        exact (PointedCone.mem_positive ℝ _).2 hv'0
      obtain ⟨τ, hτ, hv'τ⟩ := ((Δ.fan c).mem_support).1 hv'supp
      have h1 : (N : ℝ) * (-ψ c v) ≤
          (N : ℝ) * (-ψ c (fun r => if r.1 ∈ K.rays d then v r else 0)) +
            (N : ℝ) * (-m c τ hτ) (fun r => if r.1 ∈ K.rays d then 0 else v r) := by
        have eτ := (hm c τ hτ _ hv'0).2.2 hv'τ
        have ele := (hm c τ hτ v hv).1
        have hdecomp : (-m c τ hτ) v =
            (-m c τ hτ) (fun r => if r.1 ∈ K.rays d then v r else 0) +
              (-m c τ hτ) (fun r => if r.1 ∈ K.rays d then 0 else v r) := by
          have hvv : v = (fun r => if r.1 ∈ K.rays d then v r else 0) +
              (fun r => if r.1 ∈ K.rays d then 0 else v r) := by
            funext r
            by_cases hr : r.1 ∈ K.rays d <;> simp [hv'def, hv''def, hr]
          conv_lhs => rw [hvv]
          rw [map_add]
        calc (N : ℝ) * (-ψ c v) ≤ (N : ℝ) * (-m c τ hτ) v :=
              mul_le_mul_of_nonneg_left ele (Nat.cast_nonneg N)
          _ = (N : ℝ) * (-ψ c (fun r => if r.1 ∈ K.rays d then v r else 0)) +
                (N : ℝ) * (-m c τ hτ) (fun r => if r.1 ∈ K.rays d then 0 else v r) := by
              rw [hdecomp, eτ]; ring
      have h2 : (N : ℝ) * (-ψ c (fun r => if r.1 ∈ K.rays d then v r else 0)) ≤
          ∑ r, (a' r : ℝ) * (LinearMap.funLeft ℝ ℝ (Set.inclusion h) v) r := by
        rw [hψ']
        exact ha' _ (fun r => hv (Set.inclusion h r))
      have h3 : (N : ℝ) * (-m c τ hτ) (fun r => if r.1 ∈ K.rays d then 0 else v r) ≤
          ∑ r, ((fun r => if hr : r.1 ∈ K.rays d then a' ⟨r.1, hr⟩ else M) r : ℝ) *
            (fun r => if r.1 ∈ K.rays d then 0 else v r) r := by
        rw [linearMap_apply_eq_sum_single, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro r _
        by_cases hr : r.1 ∈ K.rays d
        · have hz : (fun r => if r.1 ∈ K.rays d then 0 else v r) r = 0 := by
            rw [hv''def, ite_eq_left hr]
          simp [hz]
        · have hz : (fun r => if r.1 ∈ K.rays d then 0 else v r) r = v r := by
            rw [hv''def, ite_eq_right hr]
          have haM : ((fun r => if hr : r.1 ∈ K.rays d then a' ⟨r.1, hr⟩ else M) r : ℝ) =
              (M : ℝ) := by
            show ((if hr : r.1 ∈ K.rays d then a' ⟨r.1, hr⟩ else M : ℕ) : ℝ) = (M : ℝ)
            rw [dite_eq_right hr]
          have hMr := hM ⟨τ, hτ⟩ r
          show (N : ℝ) * ((if r.1 ∈ K.rays d then 0 else v r) *
              (-m c τ hτ) (Pi.single r 1)) ≤
            ((if hr : r.1 ∈ K.rays d then a' ⟨r.1, hr⟩ else M : ℕ) : ℝ) *
              (if r.1 ∈ K.rays d then 0 else v r)
          rw [ite_eq_right hr, dite_eq_right hr]
          calc (N : ℝ) * (v r * (-m c τ hτ) (Pi.single r 1)) =
                ((N : ℝ) * (-m c τ hτ) (Pi.single r 1)) * v r := by ring
            _ ≤ (M : ℝ) * v r := mul_le_mul_of_nonneg_right hMr (hv r)
      have h4 : ∑ r, ((fun r => if hr : r.1 ∈ K.rays d then a' ⟨r.1, hr⟩ else M) r : ℝ) *
            (fun r => if r.1 ∈ K.rays d then v r else 0) r =
          ∑ r, (a' r : ℝ) * (LinearMap.funLeft ℝ ℝ (Set.inclusion h) v) r := by
        refine (Fintype.sum_of_injective (Set.inclusion h) (Set.inclusion_injective h) _ _
          (fun r hr => by
            rw [hsupp' r (fun hrd => hr ⟨⟨r.1, hrd⟩, rfl⟩)]
            simp)
          (fun r => ?_)).symm
        show (a' r : ℝ) * v (Set.inclusion h r) =
          ((if hr : r.1 ∈ K.rays d then a' ⟨r.1, hr⟩ else M : ℕ) : ℝ) *
            (if r.1 ∈ K.rays d then v (Set.inclusion h r) else 0)
        rw [dite_eq_left r.2, ite_eq_left r.2]
      calc (N : ℝ) * (-ψ c v) ≤
            (N : ℝ) * (-ψ c (fun r => if r.1 ∈ K.rays d then v r else 0)) +
              (N : ℝ) * (-m c τ hτ) (fun r => if r.1 ∈ K.rays d then 0 else v r) := h1
        _ ≤ (∑ r, (a' r : ℝ) * (LinearMap.funLeft ℝ ℝ (Set.inclusion h) v) r) +
              ∑ r, ((fun r => if hr : r.1 ∈ K.rays d then a' ⟨r.1, hr⟩ else M) r : ℝ) *
                (fun r => if r.1 ∈ K.rays d then 0 else v r) r := add_le_add h2 h3
        _ = ∑ r, ((fun r => if hr : r.1 ∈ K.rays d then a' ⟨r.1, hr⟩ else M) r : ℝ) * v r := by
            rw [← h4, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun r _ => (hsplit r).symm
    · funext r
      show (if hr : r.1 ∈ K.rays d then a' ⟨r.1, hr⟩ else M) = a' r
      rw [dite_eq_left r.2]

end HodgeAtoms
