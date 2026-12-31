module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.twist_series

public section

open scoped Classical

namespace HodgeAtoms

open QRR

/-- For each exponent `s` there is a quotient of the ring of signed series which remembers exactly
the coefficients at the exponents dividing `s`. -/
theorem TwistSeries.exists_truncation {G : Type} [AddCommMonoid G] (T : TwistData G) (s : G) :
    ∃ (A : Type) (_ : Ring A) (_ : Algebra ℂ A) (π : TwistSeries T →ₐ[ℂ] A) (ψ : A →ₗ[ℂ] ℂ),
      (∀ f, ψ (π f) = f.coeff s) ∧
      ∀ f, π f = 0 ↔ ∀ p ∈ T.anti s, f.coeff p.1 = 0 := by
  let c : RingCon (TwistSeries T) :=
    { r := fun f g => ∀ p ∈ T.anti s, f.coeff p.1 = g.coeff p.1
      iseqv := ⟨fun _ _ _ => rfl, fun h p hp => (h p hp).symm,
        fun h h' p hp => (h p hp).trans (h' p hp)⟩
      add' := fun h h' p hp => by simp only [TwistSeries.coeff_add, h p hp, h' p hp]
      mul' := by
        intro f f' g g' h h' p hp
        by_cases hg : p.1 ∈ T.K ∧ T.good p.1
        · rw [TwistSeries.coeff_mul _ _ hg, TwistSeries.coeff_mul _ _ hg]
          refine Finset.sum_congr rfl fun q hq => ?_
          obtain ⟨hp1, hp2, hps⟩ := (T.mem_anti _ _).mp hp
          obtain ⟨hq1, hq2, hqs⟩ := (T.mem_anti _ _).mp hq
          have h1 := h (q.1, q.2 + p.2) ((T.mem_anti _ _).mpr
            ⟨hq1, T.K.add_mem hq2 hp2, by rw [← add_assoc, hqs, hps]⟩)
          have h2 := h' (q.2, q.1 + p.2) ((T.mem_anti _ _).mpr
            ⟨hq2, T.K.add_mem hq1 hp2, by rw [← add_assoc, add_comm q.2, hqs, hps]⟩)
          simp only at h1 h2
          rw [h1, h2]
        · rw [TwistSeries.coeff_eq_zero _ _ hg, TwistSeries.coeff_eq_zero _ _ hg] }
  have hs : ∀ f g, c f g → f.coeff s = g.coeff s := by
    intro f g h
    by_cases hK : s ∈ T.K
    · exact h (s, 0) ((T.mem_anti _ _).mpr ⟨hK, T.K.zero_mem, add_zero s⟩)
    · rw [f.coeff_eq_zero s fun h => hK h.1, g.coeff_eq_zero s fun h => hK h.1]
  refine ⟨c.Quotient, inferInstance, inferInstance, c.mkₐ ℂ,
    { toFun := Quotient.lift (fun f => f.coeff s) hs
      map_add' := ?_
      map_smul' := ?_ }, fun f => rfl, fun f => ?_⟩
  · rintro ⟨f⟩ ⟨g⟩
    exact TwistSeries.coeff_add f g s
  · rintro r ⟨f⟩
    exact TwistSeries.coeff_smul r f s
  · have h0 : c.mkₐ ℂ f = c.mkₐ ℂ 0 ↔ c f 0 := c.eq
    rw [map_zero] at h0
    exact h0.trans ⟨fun h p hp => (h p hp).trans (TwistSeries.coeff_zero p.1),
      fun h p hp => (h p hp).trans (TwistSeries.coeff_zero p.1).symm⟩

/-- An algebra map to signed series, each coefficient of which vanishes on a deep step of the
filtration, descends to the stages after truncation. -/
theorem exists_stage_truncation {G : Type} [AddCommMonoid G] {T : TwistData G} (s : G)
    {Γ J : Type} [AddCommMonoid Γ] (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
    (Θ : EulerPoly Γ degx →ₐ[ℂ] LaurentPolynomial (TwistSeries T))
    (hΘ : ∀ s : G, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ x ∈ novikovFiltration ω degx pos n,
      ∀ a : ℤ, ((Θ x).coeff a).coeff s = 0)
    {A : Type} [Ring A] [Algebra ℂ A] (π : TwistSeries T →ₐ[ℂ] A)
    (hπ : ∀ f, π f = 0 ↔ ∀ p ∈ T.anti s, f.coeff p.1 = 0) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ Ξ : EulerStage ω degx pos n →ₐ[ℂ] LaurentPolynomial A,
      ∀ (x : EulerPoly Γ degx) (a : ℤ),
        (Ξ (Ideal.Quotient.mk (novikovFiltration ω degx pos n) x)).coeff a =
          π ((Θ x).coeff a) := by
  choose N hN using hΘ
  refine ⟨(T.anti s).sup fun p => N p.1, fun n hn => ?_⟩
  let M : LaurentPolynomial (TwistSeries T) →ₐ[ℂ] LaurentPolynomial A :=
    AddMonoidAlgebra.mapAlgHom ℤ π
  have hM : ∀ f a, (M f).coeff a = π (f.coeff a) := fun f a => rfl
  refine ⟨Ideal.Quotient.liftₐ (novikovFiltration ω degx pos n) (M.comp Θ) fun x hx => ?_,
    fun x a => rfl⟩
  refine LaurentPolynomial.ext fun a => ?_
  rw [AlgHom.comp_apply, hM]
  refine (hπ _).mpr fun p hp => ?_
  exact hN p.1 n ((Finset.le_sup (f := fun p => N p.1) hp).trans hn) x hx a

end HodgeAtoms
