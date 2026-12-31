module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.big_j_stage_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.equivariant_big_j_stage
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.equivariant_big_j_point
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.big_j_stage_family
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.equivariant_big_j_stage
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.equivariant_big_j_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkGenerator

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped TensorProduct BigOperators MonObj

namespace HodgeAtoms

open QRR

local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- At stage zero, if zero has energy less than `1` and the monoid has no nontrivial zero sums,
the Laurent scalar map `ℂ[λ, λ⁻¹] → EulerStage ω degx pos 0` is injective. -/
theorem bigJFixed_laurentToEulerStage_zero_injective {Γ J : Type} [AddCommMonoid Γ]
    (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
    (hω0 : ω 0 < 1) (hadd : ∀ d₁ d₂ : Γ, d₁ + d₂ = 0 → d₁ = 0 ∧ d₂ = 0) :
    Function.Injective (laurentToEulerStage ω degx pos 0) := by
  classical
  let fMon : Multiplicative (ℤ × Γ) →* LaurentPolynomial ℂ :=
    { toFun := fun x =>
        if (Multiplicative.toAdd x).2 = 0 then LaurentPolynomial.T (Multiplicative.toAdd x).1 else 0
      map_one' := by
        change (if (0 : Γ) = 0 then LaurentPolynomial.T (0 : ℤ) else 0) = 1
        simp [LaurentPolynomial.T_zero]
      map_mul' := fun x y => by
        change (if (Multiplicative.toAdd x).2 + (Multiplicative.toAdd y).2 = 0
            then LaurentPolynomial.T ((Multiplicative.toAdd x).1 + (Multiplicative.toAdd y).1)
            else 0) =
          (if (Multiplicative.toAdd x).2 = 0 then LaurentPolynomial.T (Multiplicative.toAdd x).1 else 0) *
          (if (Multiplicative.toAdd y).2 = 0 then LaurentPolynomial.T (Multiplicative.toAdd y).1 else 0)
        by_cases hx : (Multiplicative.toAdd x).2 = 0
        · by_cases hy : (Multiplicative.toAdd y).2 = 0
          · simp only [hx, hy, add_zero, ite_true, LaurentPolynomial.T_add]
          · simp only [hx, zero_add, hy, ite_true, ite_false, mul_zero]
        · have hxy : (Multiplicative.toAdd x).2 + (Multiplicative.toAdd y).2 ≠ 0 := by
            intro h; exact hx (hadd _ _ h).1
          simp only [hx, hxy, ite_false, zero_mul] }
  let εMon : AddMonoidAlgebra ℂ (ℤ × Γ) →ₐ[ℂ] LaurentPolynomial ℂ :=
    AddMonoidAlgebra.lift ℂ (LaurentPolynomial ℂ) (ℤ × Γ) fMon
  let εEven : MvPolynomial {j : J // Even (degx j)} ℂ →ₐ[ℂ] ℂ :=
    MvPolynomial.aeval (fun _ => (0 : ℂ))
  let εOdd : ExteriorAlgebra ℂ ({j : J // Odd (degx j)} →₀ ℂ) →ₐ[ℂ] ℂ :=
    ExteriorAlgebra.lift ℂ ⟨0, fun _ => by simp⟩
  let εBulk : BulkSuperPolynomialAlgebra ℂ degx →ₐ[ℂ] ℂ :=
    Algebra.TensorProduct.lift εEven εOdd (fun _ _ => Commute.all _ _)
  let εPoly : EulerPoly Γ degx →ₐ[ℂ] LaurentPolynomial ℂ :=
    Algebra.TensorProduct.lift εMon ((Algebra.ofId ℂ (LaurentPolynomial ℂ)).comp εBulk)
      (fun _ _ => Commute.all _ _)
  have hεVar : ∀ j : J, εPoly (eulerPolyVar Γ degx j) = 0 := by
    intro j
    change εMon 1 * algebraMap ℂ (LaurentPolynomial ℂ) (εBulk (bulkGenerator ℂ degx j)) = 0
    have hbg : εBulk (bulkGenerator ℂ degx j) = 0 := by
      unfold bulkGenerator
      by_cases hj : Even (degx j)
      · rw [dite_eq_left hj]
        change εEven (MvPolynomial.X ⟨j, hj⟩) * εOdd 1 = 0
        simp [εEven]
      · rw [dite_eq_right hj]
        change εEven 1 * εOdd (ExteriorAlgebra.ι ℂ _) = 0
        simp [εOdd]
    rw [hbg, map_zero, mul_zero]
  have hεMon : ∀ (k : ℤ) (d : Γ),
      εPoly (eulerPolyMonomial Γ degx k d) = if d = 0 then LaurentPolynomial.T k else 0 := by
    intro k d
    change εMon (AddMonoidAlgebra.single (k, d) (1 : ℂ)) *
        algebraMap ℂ (LaurentPolynomial ℂ) (εBulk 1) = _
    rw [map_one, map_one, mul_one, AddMonoidAlgebra.lift_single, one_smul]
    rfl
  have hker : ∀ x ∈ novikovFiltration ω degx pos 0, εPoly x = 0 := by
    intro x hx
    have hx' : x ∈ TwoSidedIdeal.span (novikovFiltrationGenerators ω degx pos 1) := hx
    refine TwoSidedIdeal.span_induction ?_ (map_zero εPoly)
      (fun _ _ _ _ ha hb => by rw [map_add, ha, hb, add_zero])
      (fun _ _ ha => by rw [map_neg, ha, neg_zero])
      (fun a _ _ hb => by rw [map_mul, hb, mul_zero])
      (fun _ b _ ha => by rw [map_mul, ha, zero_mul]) hx'
    intro g hg
    rcases hg with ⟨d, hd, rfl⟩ | ⟨ℓ, hlen, -, rfl⟩ | ⟨j, -, rfl⟩
    · have hd0 : d ≠ 0 := by
        intro h0
        rw [h0] at hd
        push_cast at hd
        linarith
      change εPoly (eulerPolyMonomial Γ degx 0 d) = 0
      rw [hεMon 0 d, ite_eq_right hd0]
    · cases ℓ with
      | nil => simp at hlen
      | cons j tl =>
        rw [List.map_cons, List.prod_cons, map_mul, hεVar j, zero_mul]
    · exact hεVar j
  let ε0 : EulerStage ω degx pos 0 →ₐ[ℂ] LaurentPolynomial ℂ :=
    Ideal.Quotient.liftₐ (novikovFiltration ω degx pos 0) εPoly hker
  have hcomp : ε0.comp (laurentToEulerStage ω degx pos 0) = AlgHom.id ℂ (LaurentPolynomial ℂ) := by
    apply AddMonoidAlgebra.algHom_ext
    · intro k
      change ε0 (laurentToEulerStage ω degx pos 0 (LaurentPolynomial.T k)) = LaurentPolynomial.T k
      rw [laurentToEulerStage_def, AlgHom.comp_apply, laurentToEulerPoly_T]
      change εPoly (eulerPolyMonomial Γ degx k 0) = LaurentPolynomial.T k
      rw [hεMon k 0, ite_eq_left rfl]
    · ext
  intro u v huv
  have := congrArg ε0 huv
  have hu : ε0 (laurentToEulerStage ω degx pos 0 u) = u := by
    have := AlgHom.congr_fun hcomp u
    simpa using this
  have hv : ε0 (laurentToEulerStage ω degx pos 0 v) = v := by
    have := AlgHom.congr_fun hcomp v
    simpa using this
  rw [← hu, ← hv, this]

/-- Unfolding equation for `stageBasisCoordinates`. -/
theorem bigJFixed_stageBasisCoordinates_eq {Γ J ν M : Type} [AddCommMonoid Γ] [LinearOrder J]
    [Fintype ν] [AddCommGroup M] [Module (Polynomial ℂ) M]
    (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ) (b : Module.Basis ν (Polynomial ℂ) M)
    (n : ℕ) (s : EulerStage ω degx pos n) (h : M) :
    stageBasisCoordinates ω degx pos b n s h =
      ∑ j, (s * laurentToEulerStage ω degx pos n (Polynomial.toLaurent (b.repr h j))) ⊗ₜ[ℂ]
        Finsupp.single j 1 := by
  rfl

/-- Unfolding equivalence for `IsBigJStageFamily`. -/
theorem bigJFixed_isBigJStageFamily_iff {Γ J ν M : Type} [AddCommMonoid Γ] [LinearOrder J]
    [Fintype ν] [AddCommGroup M] [Module (Polynomial ℂ) M]
    (degΓ : Γ →+ ℤ) (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
    (b : Module.Basis ν (Polynomial ℂ) M) (deg : ν → ℕ) (bd : ν → M) (one : M)
    (corr : ∀ m : ℕ, Γ → (Fin m → ν) → (Fin m → ℕ) → Polynomial ℂ)
    (a : Γ → (J →₀ ℕ) → ℤ → M) :
    IsBigJStageFamily degΓ ω degx pos b deg bd one corr a ↔
      ∃ t : ∀ n, EulerLoopStage ω degx pos (ν →₀ ℂ) n,
        (∀ n, eulerLoopTransition ω degx pos (ν →₀ ℂ) n (t (n + 1)) = t n) ∧
        (∀ n, t n ∈ Submodule.span ℂ
          {u | ∃ (d : Γ) (m : J →₀ ℕ) (l k : ℕ) (v : ν →₀ ℂ),
            (∀ i ∈ v.support, Even (degΓ d + m.sum (fun j r => (r : ℤ) * degx j) + (deg i : ℤ))) ∧
            u = (HahnSeries.single (k : ℤ) (eulerStageMonomial ω degx pos n d m *
              laurentToEulerStage ω degx pos n (LaurentPolynomial.T (l : ℤ))) :
                LaurentSeries (EulerStage ω degx pos n)) ⊗ₜ[ℂ] v}) ∧
        t 0 = 0 ∧
        ∀ (n : ℕ) (k : ℤ),
          ∑ᶠ p : Γ × (J →₀ ℕ), stageBasisCoordinates ω degx pos b n
              (eulerStageMonomial ω degx pos n p.1 p.2) (a p.1 p.2 k) =
            (if k = 1 then stageBasisCoordinates ω degx pos b n 1 one else 0) +
              eulerLoopCoeff ω degx pos (ν →₀ ℂ) n k (t n) +
              if k < 0 then ∑ i, stageBasisCoordinates ω degx pos b n
                (equivariantBigJStageCoefficient degΓ ω degx pos deg corr n (t n) (-k - 1).toNat i)
                (bd i) else 0 := by
  rfl

/-- Unfolding equation for `equivariantBigJStageCoefficient`. -/
theorem bigJFixed_equivariantBigJStageCoefficient_eq {Γ J ν : Type} [AddCommMonoid Γ]
    [LinearOrder J] [Fintype ν]
    (degΓ : Γ →+ ℤ) (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ) (deg : ν → ℕ)
    (corr : ∀ m : ℕ, Γ → (Fin m → ν) → (Fin m → ℕ) → Polynomial ℂ)
    (n : ℕ) (t : EulerLoopStage ω degx pos (ν →₀ ℂ) n) (k₀ : ℕ) (i : ν) :
    equivariantBigJStageCoefficient degΓ ω degx pos deg corr n t k₀ i =
      eulerStageTwist ω degx pos degΓ (deg i) n
        (∑ᶠ a ∈ {a : Σ m : ℕ, Γ × (Fin m → ℕ) |
            ¬ (a.1 = 0 ∧ a.2.1 = 0) ∧ ¬ (a.1 = 1 ∧ a.2.1 = 0)},
          (((a.1.factorial : ℂ)⁻¹ * (-1) ^ (∑ j, a.2.2 j)) •
            Ideal.Quotient.mk (novikovFiltration ω degx pos n) (eulerPolyMonomial Γ degx 0 a.2.1)) *
            eulerStageCorrelator ω degx pos degΓ (basisCorrelatorExtension corr)
              Finsupp.basisSingleOne deg n a.2.1
              (Fin.snoc (α := fun _ => EulerStage ω degx pos n ⊗[ℂ] (ν →₀ ℂ))
                (fun j => eulerLoopCoeff ω degx pos (ν →₀ ℂ) n (a.2.2 j : ℤ) t)
                (1 ⊗ₜ[ℂ] Finsupp.single i 1))
              (Fin.snoc (α := fun _ => ℕ) a.2.2 k₀)) := by
  rfl

/-- Unfolding equivalence for `IsEquivariantBigJPoint`. -/
theorem bigJFixed_isEquivariantBigJPoint_iff
    (Y : SmoothProjectiveComplexVariety) [ModObj (T').X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (A : InvertibleSheaf Y.over.left) {J : Type} [LinearOrder J] (degx : J → ℤ) (pos : J → ℕ)
    (fam : effectiveNumericalCurveClasses Y.over.hom → (J →₀ ℕ) →
      LocalizedBorelLoopCohomology (ComplexPoint Y.over) ℂ) :
    IsEquivariantBigJPoint Y A degx pos fam ↔
      let M := BorelCohomologyRing (ComplexPoint Y.over) ℂ
      letI : Module (Polynomial ℂ) M := Module.compHom M (Polynomial.aeval (R := ℂ)
        (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
      ∃ (N : ℕ) (b : Module.Basis (Fin N) (Polynomial ℂ) M) (deg : Fin N → ℕ) (bd : Fin N → M)
        (corr : ∀ m : ℕ, effectiveNumericalCurveClasses Y.over.hom → (Fin m → Fin N) →
          (Fin m → ℕ) → Polynomial ℂ)
        (a : effectiveNumericalCurveClasses Y.over.hom → (J →₀ ℕ) → ℤ → M),
        (∀ i k, k ≠ deg i → (b i) k = 0) ∧
        (∀ i j, IsGeometricBorelDescendantValue Y 3 0 ![b j, bd i, 1] (fun _ => 0)
          (if i = j then 1 else 0)) ∧
        (∀ m d, (d ≠ 0 ∨ 3 ≤ m) → ∀ i k,
          IsGeometricBorelDescendantValue Y m d (fun l => b (i l)) k (corr m d i k)) ∧
        (∀ d m, BorelLoopExpansionAtInfinity (ComplexPoint Y.over) ℂ (fam d m) (a d m)) ∧
        IsBigJStageFamily (novikovDegree Y) (energyOnEffectiveNumericalClasses Y.over.hom A) degx pos
          b deg bd 1 corr a := by
  rfl

end HodgeAtoms
