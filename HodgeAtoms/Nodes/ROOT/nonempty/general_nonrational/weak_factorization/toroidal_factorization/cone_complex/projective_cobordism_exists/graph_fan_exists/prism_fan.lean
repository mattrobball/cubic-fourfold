module

public import Mathlib.Geometry.Convex.Cone.Simplicial
public import TauCeti.Geometry.Toric.Algebraic.Fan.Basic
public import TauCeti.Geometry.Convex.Cone.Face.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.projective_cobordism_exists.graph_fan_exists.lower_hull
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.projective_cobordism_exists.graph_fan_exists.prism
import Mathlib.Algebra.Order.Pi

/-!
# The fan of one prism

For integral heights such that the tight generators of every admissible form are linearly
independent, the lower faces of the prism generators form a simplicial fan with support the prism.
Its cones are the domains of linearity of one function, and any common multiple of finitely many
denominators makes the linear pieces integral.
-/

public section

namespace HodgeAtoms

open TauCeti.Toric

/-- The simplicial fan of the lower faces of the generators of a prism, with its support function
`Ψ` and a denominator `D` for its linear pieces. -/
theorem exists_prism_fan {A R : Type*} [Finite A] [Fintype R] [DecidableEq R] {a : A → R → ℤ}
    {S : Set (PointedCone ℝ (R → ℝ))} {ψ : (R → ℝ) → ℝ}
    (hS : ∀ v : R → ℝ, 0 ≤ v → ∃ σ ∈ S, v ∈ σ)
    (hu : ∀ σ ∈ S, σ = PointedCone.hull ℝ
      ((fun b => (Int.castAddHom ℝ).compLeft R (a b)) '' {b | (Int.castAddHom ℝ).compLeft R (a b) ∈ σ}))
    (hu0 : ∀ b, 0 ≤ (Int.castAddHom ℝ).compLeft R (a b)) (hune : ∀ b, a b ≠ 0)
    (hψ : ∀ σ ∈ S, ∃ m : (R → ℝ) →ₗ[ℝ] ℝ, ∀ v, 0 ≤ v → m v ≤ ψ v ∧ (m v = ψ v ↔ v ∈ σ))
    (hneg : ∀ v, 0 ≤ v → v ≠ 0 → ψ v < 0)
    (hint : ∀ b, ∃ k : ℤ, ψ ((Int.castAddHom ℝ).compLeft R (a b)) = k)
    (hi : IsIntegralLattice (((Int.castAddHom ℝ).compLeft R).prodMap (Int.castAddHom ℝ)))
    {x : A ⊕ R → (R → ℝ) × ℝ}
    (hx : x = Sum.elim (fun b => ((Int.castAddHom ℝ).compLeft R (a b),
      ψ ((Int.castAddHom ℝ).compLeft R (a b)))) (fun r => (Pi.single r 1, 0)))
    {ω : A ⊕ R → ℝ} (hω : ∀ j, ∃ k : ℤ, ω j = k)
    (hind : ∀ m : (R → ℝ) × ℝ →ₗ[ℝ] ℝ, (∀ j, m (x j) ≤ ω j) →
      LinearIndependent ℝ fun j : {j // m (x j) = ω j} => x j) :
    ∃ B : Fan (((Int.castAddHom ℝ).compLeft R).prodMap (Int.castAddHom ℝ)),
      (∀ κ, κ ∈ B.cones ↔ ∃ m : (R → ℝ) × ℝ →ₗ[ℝ] ℝ, (∀ j, m (x j) ≤ ω j) ∧
        κ = PointedCone.hull ℝ (x '' {j | m (x j) = ω j})) ∧
      (∀ κ ∈ B.cones, κ.IsSimplicial) ∧
      B.support = {p | 0 ≤ p.1 ∧ ψ p.1 ≤ p.2 ∧ p.2 ≤ 0} ∧
      ∃ (Ψ : (R → ℝ) × ℝ → ℝ) (D : ℕ), 0 < D ∧
        (∀ m : (R → ℝ) × ℝ →ₗ[ℝ] ℝ, (∀ j, m (x j) ≤ ω j) → ∀ p ∈ B.support,
          m p ≤ Ψ p ∧ (m p = Ψ p ↔ p ∈ PointedCone.hull ℝ (x '' {j | m (x j) = ω j}))) ∧
        ∀ D' : ℕ, 0 < D' → D ∣ D' → ∀ κ ∈ B.cones, ∃ m : (R → ℝ) × ℝ →ₗ[ℝ] ℝ,
          (∀ n : (R → ℤ) × ℤ, ∃ k : ℤ,
            m (((Int.castAddHom ℝ).compLeft R).prodMap (Int.castAddHom ℝ) n) = k) ∧
          ∀ p ∈ B.support, m p ≤ D' * Ψ p ∧ (m p = D' * Ψ p ↔ p ∈ κ) := by
  classical
  have := Fintype.ofFinite A
  have : FiniteDimensional ℝ ((R → ℝ) × ℝ) := inferInstance
  choose k hk using hint
  choose w hw using hω
  let n : A ⊕ R → (R → ℤ) × ℤ := Sum.elim (fun b => (a b, k b)) fun r => (Pi.single r 1, 0)
  have hn : ∀ j, ((Int.castAddHom ℝ).compLeft R).prodMap (Int.castAddHom ℝ) (n j) = x j := by
    rw [hx]
    rintro (b | r)
    · exact Prod.ext rfl (hk b).symm
    · refine Prod.ext (funext fun s => ?_) Int.cast_zero
      change (((Pi.single r 1 : R → ℤ) s : ℤ) : ℝ) = (Pi.single r 1 : R → ℝ) s
      rw [Pi.single_apply, Pi.single_apply]
      split_ifs <;> simp
  have hprism : (PointedCone.hull ℝ (Set.range x) : Set ((R → ℝ) × ℝ)) =
      {p | 0 ≤ p.1 ∧ ψ p.1 ≤ p.2 ∧ p.2 ≤ 0} := by
    rw [hx]
    exact hull_prism hS hu hu0 hψ hneg
  have hpos : ∃ f : (R → ℝ) × ℝ →ₗ[ℝ] ℝ, ∀ j, 0 < f (x j) := by
    refine ⟨(∑ r, LinearMap.proj r).comp (LinearMap.fst ℝ (R → ℝ) ℝ), ?_⟩
    have h1 : ∀ v : R → ℝ, 0 ≤ v → v ≠ 0 → 0 < ∑ r, v r := fun v hv h0 =>
      lt_of_le_of_ne (Finset.sum_nonneg fun r _ => hv r) fun h => h0 (funext fun r =>
        (Finset.sum_eq_zero_iff_of_nonneg fun r _ => hv r).1 h.symm r (Finset.mem_univ r))
    have h2 : ∀ p : (R → ℝ) × ℝ, ((∑ r, LinearMap.proj r).comp (LinearMap.fst ℝ (R → ℝ) ℝ) :
        (R → ℝ) × ℝ →ₗ[ℝ] ℝ) p = ∑ r, p.1 r := fun p => by
      rw [LinearMap.comp_apply, LinearMap.sum_apply]
      rfl
    rw [hx]
    rintro (b | r)
    · rw [h2]
      refine h1 _ (hu0 b) fun h => hune b (funext fun r => ?_)
      exact Int.cast_injective (α := ℝ) ((congrFun h r).trans Int.cast_zero.symm)
    · rw [h2]
      refine h1 _ (Pi.single_nonneg.2 zero_le_one) fun h => ?_
      simpa using congrFun h r
  obtain ⟨B, hB1, hB2, hB3⟩ := exists_lowerFaceFan (ι := A ⊕ R) (n := n) (ω := ω) hi
    (by simpa only [hn] using hpos) (fun m hm => by
      have h := hind m (by simpa only [hn] using hm)
      have h' : (fun j => ((Int.castAddHom ℝ).compLeft R).prodMap (Int.castAddHom ℝ) (n j)) = x :=
        funext hn
      rw [← h'] at h
      exact h)
  simp only [hn] at hB1 hB3
  have hB3' : B.support = PointedCone.hull ℝ (Set.range x) := hB3
  obtain ⟨Ψ, hΨ⟩ := exists_upper_envelope (ω := ω) hpos
  have hcone : ∀ κ : B.cones, ∃ (D : ℕ) (m : (R → ℝ) × ℝ →ₗ[ℝ] ℝ), 0 < D ∧
      (∀ n' : (R → ℤ) × ℤ, ∃ k : ℤ,
        m (((Int.castAddHom ℝ).compLeft R).prodMap (Int.castAddHom ℝ) n') = k) ∧
      ∀ p ∈ B.support, m p ≤ D * Ψ p ∧ (m p = D * Ψ p ↔ p ∈ κ.1) := by
    rintro ⟨κ, hκ⟩
    obtain ⟨m, hm, rfl⟩ := (hB1 κ).1 hκ
    obtain ⟨D, m', hD, hm'1, hm'2, hm'3⟩ := exists_integral_admissible (n := n) (w := w) (m := m) hi
      (by simpa only [hn, hw] using hm)
    simp only [hn, ← hw] at hm'2 hm'3
    have hD' : (0 : ℝ) < D := Nat.cast_pos.2 hD
    refine ⟨D, m', hD, hm'1, fun p hp => ?_⟩
    have h1 : ∀ v, ((D : ℝ)⁻¹ • m') v = (D : ℝ)⁻¹ * m' v := fun v => rfl
    have h2 : ∀ (s t : ℝ), (D : ℝ)⁻¹ * s = t ↔ s = D * t := fun s t => inv_mul_eq_iff_eq_mul₀ hD'.ne'
    have h3 : ∀ (s t : ℝ), (D : ℝ)⁻¹ * s ≤ t ↔ s ≤ D * t := fun s t => inv_mul_le_iff₀ hD'
    have h4 := hΨ ((D : ℝ)⁻¹ • m') (fun j => by
      rw [h1, h3]
      exact hm'2 j) p (hB3'.subset hp)
    simp only [h1, h2, h3, hm'3] at h4
    exact h4
  choose D m hD hm1 hm2 using hcone
  have := B.finite_cones.fintype
  refine ⟨B, hB1, hB2, hB3'.trans hprism, Ψ, ∏ κ, D κ, Finset.prod_pos fun κ _ => hD κ,
    fun m hm p hp => hΨ m hm p (hB3'.subset hp), fun D' hD' hdvd κ hκ => ?_⟩
  obtain ⟨q, rfl⟩ := (Finset.dvd_prod_of_mem D (Finset.mem_univ ⟨κ, hκ⟩)).trans hdvd
  have hq : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_mul_pos_left hD')
  refine ⟨(q : ℝ) • m ⟨κ, hκ⟩, fun n' => ?_, fun p hp => ?_⟩
  · obtain ⟨k', hk'⟩ := hm1 ⟨κ, hκ⟩ n'
    refine ⟨q * k', ?_⟩
    rw [LinearMap.smul_apply, hk', smul_eq_mul]
    push_cast
    rfl
  · have h1 : ((D ⟨κ, hκ⟩ * q : ℕ) : ℝ) * Ψ p = q * (D ⟨κ, hκ⟩ * Ψ p) := by
      push_cast
      ring
    rw [LinearMap.smul_apply, smul_eq_mul, h1, mul_le_mul_iff_right₀ hq,
      mul_right_inj' hq.ne']
    exact hm2 ⟨κ, hκ⟩ p hp

end HodgeAtoms
