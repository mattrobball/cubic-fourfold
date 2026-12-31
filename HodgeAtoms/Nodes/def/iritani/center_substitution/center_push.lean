module

public import HodgeAtoms.Nodes.«def».iritani.center_substitution.substitution_kernel
public import HodgeAtoms.Nodes.«def».iritani.divisor_shifted_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_convergent_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_tangent_first_chern_degree
public import Mathlib.RingTheory.LaurentSeries
public import HodgeAtoms.Nodes.«def».iritani.center_substitution.marked_value_linear
import HodgeAtoms.Nodes.«def».iritani.center_substitution.substitution_kernel.api
import HodgeAtoms.Nodes.«def».iritani.center_substitution.convergent_of_divisor
import HodgeAtoms.Nodes.«def».iritani.center_substitution.convergent_push
import HodgeAtoms.Nodes.«def».iritani.center_substitution.gaussian_exchange
import HodgeAtoms.Nodes.«def».iritani.center_substitution.divisor_shift_extend
import HodgeAtoms.Nodes.«def».iritani.center_substitution.divisor_shift_cancel
import HodgeAtoms.Nodes.«def».iritani.divisor_shifted_fourier_solution_value.api
import Mathlib.Tactic.LinearCombination

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical DirectSum

namespace HodgeAtoms

variable (D : CenterSubstitutionData.{0}) (Y : SmoothProjectiveComplexVariety)
local notation "HC" => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
local notation "toC" => DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)))

/-- The substitution of the input series into a factorization over the center. The factors `τ`, `v`
of the center, whose value is a linear operator applied to the coefficients `input`, are carried by
the substitution kernel to factors in the variables of the total space, whose value is the same
operator applied to the substituted series. The degrees, the support and the initial values are
carried along. -/
theorem CenterSubstitutionData.exists_convergentValue_of_factors
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.structureMap]
    [IsProper (Y.over.left ↘ Spec (.of Complex))]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      (Y.over.left ↘ Spec (.of Complex))]
    (e : effectiveNumericalCurveClasses Y.structureMap →+ D.ZG) (he : Function.Injective e)
    (hrange : ∀ y, y ∈ D.DZc ↔ ∃ d, e d = y)
    (hwtZ : ∀ d, D.wtZ (e d) = 2 * numericalTangentFirstChernDegree (k := Complex)
      (X := Y.over.left) (TopologicalSpace.dim Y.over.left) d)
    (hdegLam : ∀ l, Even (D.degLam l)) (hwB : ∀ b, Even (D.wB b - D.labelDegree b))
    (a : D.BW) [Nonempty D.B]
    (ρ : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2))
    (hδ : ∀ d, ∀ β ∈ representedStableMapHomologyClasses Y.over d,
      ((TopCat.of (ComplexPoint Y.over)).singularKronecker (R := ModuleCat.of ℚ ℚ)
        (M := ModuleCat.of ℚ ℚ) ℚ 2 ρ).hom
          ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1
            (TopCat.of (ComplexPoint Y.over)) 2
            (HodgeAtoms.IntegralKronecker.homologyComparison
              (TopCat.of (ComplexPoint Y.over)) 2 β)) = (D.rd (e d) : ℚ))
    (c : ℂ) (h : HC) (hh : h = c • (toC (DirectSum.of _ 2 ρ) : HC)) (hnil : IsNilpotent h)
    (s : ℂ) (hs : s ≠ 0)
    (G : LaurentSeries (LaurentPolynomial HC) →ₗ[ℂ] LaurentSeries (LaurentPolynomial HC))
    (hG : ∀ (f : LaurentSeries (LaurentPolynomial HC)) (n : ℤ), (∀ k < n, f.coeff k = 0) →
      ∀ k < n, (G f).coeff k = 0)
    (series : D.DW → (D.BW →₀ ℕ) → LaurentSeries (LaurentPolynomial HC))
    (input : D.ZG → (D.B →₀ ℕ) → LaurentSeries (LaurentPolynomial HC))
    (hinput : ∀ dZ ∉ D.DZc, ∀ e, input dZ e = 0)
    (hbridge : ∀ l ∈ D.Eff, ∀ m : D.BW →₀ ℕ, (∀ j, Odd (D.θW j) → m j ≤ 1) → ∀ k : ℤ,
      (Function.support fun x : D.ZG × (D.B →₀ ℕ) =>
        D.kappa x.1 x.2 (l, m) • (input x.1 x.2).coeff k).Finite ∧
      ∑ d ∈ (D.hfincoord l).toFinset, (series d m).coeff k =
        ∑ᶠ x : D.ZG × (D.B →₀ ℕ), D.kappa x.1 x.2 (l, m) • (input x.1 x.2).coeff k)
    (hodd : ∀ dZ e, (∃ b, Odd (D.labelDegree b) ∧ 1 < e b) → input dZ e = 0)
    (hseries : ∀ d m, (∃ j, Odd (D.θW j) ∧ 1 < m j) → series d m = 0)
    (horder : ∀ dZ ∈ D.DZc, ∃ c : ℤ, ∀ e k, (input dZ e).coeff k ≠ 0 →
      -k ≤ e.sum (fun b n => (n : ℤ) * D.kOf b) + c)
    (τ : effectiveNumericalCurveClasses Y.structureMap × ℤ → (D.B →₀ ℕ) → HC)
    (v : effectiveNumericalCurveClasses Y.structureMap × ℤ → (D.B →₀ ℕ) → Polynomial HC)
    (hv0 : v 0 0 = Polynomial.C (s • (1 : HC)))
    (hsupp : ∀ x m, x.2 < 0 ∨ (∃ b, Odd (D.labelDegree b) ∧ 1 < m b) → τ x m = 0 ∧ v x m = 0)
    (hτdeg : ∀ x m (n : ℕ), (n : ℤ) + (D.wtZ (e x.1) - 2 * x.2 +
      m.sum fun b n => (n : ℤ) * D.wB b) ≠ 2 → (τ x m) n = 0)
    (hvdeg : ∀ x m (k n : ℕ), (n : ℤ) + 2 * (k : ℤ) + (D.wtZ (e x.1) - 2 * x.2 +
      m.sum fun b n => (n : ℤ) * D.wB b) ≠ 0 → ((v x m).coeff k) n = 0)
    (hval : letI : Module ℚ (LaurentPolynomial HC) := Module.compHom _ (algebraMap ℚ ℂ)
      DivisorShiftedFourierSolutionValue Y D.labelDegree (fun d => (d, (0 : ℤ))) h
        (fun d => c * (D.rd (e d) : ℂ)) τ v (fun x m p => (s • (IsNilpotent.exp
          (LaurentPolynomial.C h * LaurentPolynomial.T (-1)) * (G (input (e x.1) m)).coeff
            (x.2 + (D.rd (e x.1) - m.sum fun b n => (n : ℤ) * D.kOf b)))).coeff p)) :
    ∃ (σ : D.Lam × ℤ → (D.BW →₀ ℕ) → HC) (u : D.Lam × ℤ → (D.BW →₀ ℕ) → Polynomial HC),
      (∀ x m, x.1 ∉ D.Eff ∨ (∃ j, Odd (D.θW j) ∧ 1 < m j) → σ x m = 0 ∧ u x m = 0) ∧
      (∀ x m (n : ℕ), (σ x m) n ≠ 0 → (n : ℤ) + (D.degLam x.1 - 2 * x.2) +
        m.sum (fun j n => (n : ℤ) * D.θW j) = 2) ∧
      (∀ x m (k n : ℕ), ((u x m).coeff k) n ≠ 0 → (n : ℤ) + 2 * (k : ℤ) +
        (D.degLam x.1 - 2 * x.2) + m.sum (fun j n => (n : ℤ) * D.θW j) = 0) ∧
      (∀ k : ℤ, k ≤ 0 → σ (0, k) 0 = if k = 0 then h else 0) ∧
      (∀ k : ℤ, k ≤ 0 → u (0, k) 0 = if k = 0 then Polynomial.C (s • (1 : HC)) else 0) ∧
      letI : Module ℚ (LaurentPolynomial HC) := Module.compHom _ (algebraMap ℚ ℂ)
      OrdinaryFourierSolutionConvergentValue Y D.θW (fun d => (D.push (e d), D.rd (e d))) σ u
        (fun x m p => (s • (IsNilpotent.exp
          (LaurentPolynomial.C h * LaurentPolynomial.T (-1)) *
            ∑ d ∈ (D.hfincoord x.1).toFinset, (G (series d m)).coeff x.2)).coeff p) := by
  let _ : Module ℚ (LaurentPolynomial HC) := Module.compHom _ (algebraMap ℚ ℂ)
  obtain ⟨wt, hwt⟩ := exists_exponentWeight D.wtZ D.wB
  obtain ⟨wt', hwt'⟩ := exists_exponentWeight D.degLam D.θW
  -- the exponents of the center in the group
  let ι : effectiveNumericalCurveClasses Y.structureMap × ℤ →+ D.ZG × ℤ :=
    e.prodMap (AddMonoidHom.id ℤ)
  have hι : Function.Injective ι := by
    rintro ⟨d, x⟩ ⟨d', x'⟩ h
    exact Prod.ext (he (congrArg Prod.fst h :)) (congrArg Prod.snd h :)
  have hιr : ∀ y : D.ZG × ℤ, y.1 ∈ D.DZc → ∃ x, ι x = y ∧ e x.1 = y.1 ∧ x.2 = y.2 := by
    rintro ⟨y, k⟩ hy
    obtain ⟨d, rfl⟩ := (hrange y).mp hy
    exact ⟨(d, k), rfl, rfl, rfl⟩
  have hιn : ∀ y : D.ZG × ℤ, y.1 ∉ D.DZc → ¬ ∃ x, ι x = y := by
    rintro y hy ⟨x, rfl⟩
    exact hy ((hrange _).mpr ⟨x.1, rfl⟩)
  let τ₁ := Function.extend ι τ 0
  let v₁ := Function.extend ι v 0
  have hτ₁ : ∀ x, τ₁ (ι x) = τ x := fun x => hι.extend_apply _ _ _
  have hv₁ : ∀ x, v₁ (ι x) = v x := fun x => hι.extend_apply _ _ _
  have hτ₁n : ∀ y : D.ZG × ℤ, y.1 ∉ D.DZc → τ₁ y = 0 := fun y hy =>
    Function.extend_apply' _ _ _ (hιn y hy)
  have hv₁n : ∀ y : D.ZG × ℤ, y.1 ∉ D.DZc → v₁ y = 0 := fun y hy =>
    Function.extend_apply' _ _ _ (hιn y hy)
  have hsupp₁ : ∀ (y : D.ZG × ℤ) m, ¬ (y.1 ∈ D.DZc ∧ 0 ≤ y.2) ∨
      (∃ b, Odd (D.labelDegree b) ∧ 1 < m b) → τ₁ y m = 0 ∧ v₁ y m = 0 := by
    intro y m h
    by_cases hy : y.1 ∈ D.DZc
    · obtain ⟨x, rfl, -, hx⟩ := hιr y hy
      rw [hτ₁, hv₁]
      refine hsupp x m (h.imp_left fun h => ?_)
      rw [hx]
      exact not_le.mp fun h' => h ⟨hy, h'⟩
    · rw [hτ₁n y hy, hv₁n y hy]
      exact ⟨rfl, rfl⟩
  have hτdeg₁ : ∀ (y : D.ZG × ℤ) m (n : ℕ), (τ₁ y m) n ≠ 0 → (n : ℤ) + wt (y, m) = 2 := by
    intro y m n hn
    by_cases hy : y.1 ∈ D.DZc
    · obtain ⟨x, rfl, hx, hx'⟩ := hιr y hy
      rw [hτ₁] at hn
      by_contra hc
      refine hn (hτdeg x m n ?_)
      rw [hx, hx']
      exact fun h => hc ((congrArg _ (hwt _ _ _)).trans h)
    · rw [hτ₁n y hy] at hn
      exact (hn rfl).elim
  have hvdeg₁ : ∀ (y : D.ZG × ℤ) m (k n : ℕ), ((v₁ y m).coeff k) n ≠ 0 →
      (n : ℤ) + 2 * (k : ℤ) + wt (y, m) = 0 := by
    intro y m k n hn
    by_cases hy : y.1 ∈ D.DZc
    · obtain ⟨x, rfl, hx, hx'⟩ := hιr y hy
      rw [hv₁] at hn
      by_contra hc
      refine hn (hvdeg x m k n ?_)
      rw [hx, hx']
      exact fun h => hc ((congrArg _ (hwt _ _ _)).trans h)
    · rw [hv₁n y hy] at hn
      exact (hn (by rw [Pi.zero_apply, Polynomial.coeff_zero]; rfl)).elim
  have hτ0 : τ 0 0 = h := ((divisorShiftedFourierSolutionValue_def Y _ _ _ _ _ _ _).mp hval).1
  have hτ₁0 : τ₁ 0 0 = h := by rw [← map_zero ι, hτ₁]; exact hτ0
  have hv₁0 : v₁ 0 0 = Polynomial.C (s • (1 : HC)) := by rw [← map_zero ι, hv₁]; exact hv0
  have hwtZev : ∀ y ∈ D.DZc, Even (D.wtZ y) := by
    intro y hy
    obtain ⟨d, rfl⟩ := (hrange y).mp hy
    rw [hwtZ]
    exact even_two_mul _
  have hsumpar : ∀ m : D.B →₀ ℕ, Even ((m.sum fun b n => (n : ℤ) * D.wB b) -
      m.sum fun b n => (n : ℤ) * D.labelDegree b) := by
    intro m
    rw [Finsupp.sum, Finsupp.sum, ← Finset.sum_sub_distrib]
    refine Finset.even_sum _ fun b _ => ?_
    rw [← mul_sub]
    exact (hwB b).mul_left _
  -- the convergent value over the center
  have hval₁ := divisorShiftedFourierSolutionValue_extend Y D.labelDegree _ h _ ι hι hval
  let E₁ : effectiveNumericalCurveClasses Y.structureMap →+ D.ZG × ℤ :=
    ι.comp (AddMonoidHom.inl _ ℤ)
  have hE₁ : ∀ d, E₁ d = (e d, 0) := fun d => rfl
  have hE₁c : ∀ d, (E₁ d).1 ∈ D.DZc := fun d => (hrange _).mpr ⟨d, rfl⟩
  have hconv : OrdinaryFourierSolutionConvergentValue Y D.labelDegree E₁ τ₁ v₁
      (Function.extend ι (fun x m p => (s • (IsNilpotent.exp
          (LaurentPolynomial.C h * LaurentPolynomial.T (-1)) * (G (input (e x.1) m)).coeff
            (x.2 + (D.rd (e x.1) - m.sum fun b n => (n : ℤ) * D.kOf b)))).coeff p) 0) := by
    refine DivisorShiftedFourierSolutionValue.convergentValue Y D.labelDegree E₁ D.DZc D.RK
      D.hDZrk D.hDZTop hE₁c (fun d hd => he (hd.trans (map_zero e).symm))
      (fun l => Set.Subsingleton.finite fun d hd d' hd' => he (hd.trans hd'.symm))
      0 (fun d => by rw [hE₁]; simp) wt (fun d => ?_) ρ (fun d => (D.rd (e d) : ℚ)) hδ
      (by simp) c τ₁ v₁ _ (fun l k m hl => hsupp₁ (l, k) m (Or.inl fun h => hl ?_)) ?_ ?_
    · rw [hE₁, hwt, hwtZ, Finsupp.sum_zero_index, mul_zero, sub_zero, add_zero]
    · exact ⟨h.1, by simpa using h.2⟩
    · intro y m n hn
      have hy : y.1 ∈ D.DZc := by
        by_contra hy
        rw [hτ₁n y hy] at hn
        exact hn rfl
      have h1 := hτdeg₁ y m n hn
      have h2 := hwt y.1 y.2 m
      obtain ⟨u, hu⟩ := hwtZev _ hy
      obtain ⟨w, hw⟩ := hsumpar m
      rw [show (y, m) = ((y.1, y.2), m) from rfl, h2] at h1
      have h3 : (Odd n ↔ Odd (n : ℤ)) := (Int.odd_natCast n).symm
      rw [h3, Int.odd_iff, Int.odd_iff]
      omega
    · rw [← hh]
      simp only [Rat.cast_intCast]
      exact hval₁
  -- the vanishing below the source cone
  have hlow : ∀ dZ ∈ D.DZc, ∀ m : D.B →₀ ℕ,
      ∀ k < D.rd dZ - m.sum (fun b n => (n : ℤ) * D.kOf b), (G (input dZ m)).coeff k = 0 := by
    intro dZ hdZ m k hk
    obtain ⟨d, rfl⟩ := (hrange dZ).mp hdZ
    let K : AddSubmonoid ((effectiveNumericalCurveClasses Y.structureMap × ℤ) × (D.B →₀ ℕ)) :=
      { carrier := {p | 0 ≤ p.1.2}
        zero_mem' := le_refl (0 : ℤ)
        add_mem' := fun {a b} h h' => add_nonneg (a := a.1.2) (b := b.1.2) h h' }
    have hz : ∀ p : ℤ, _ := fun p => divisorShiftedFourierSolutionValue_eq_zero_of_not_mem Y
      D.labelDegree _ h _ K (fun d => le_refl (0 : ℤ))
      (fun x hx => (hsupp x.1 x.2 (Or.inl (not_le.mp hx))).1)
      (fun x hx => (hsupp x.1 x.2 (Or.inl (not_le.mp hx))).2) hval
      ((d, k - (D.rd (e d) - m.sum fun b n => (n : ℤ) * D.kOf b)), m)
      (fun h => absurd (show (0 : ℤ) ≤ k - (D.rd (e d) - m.sum fun b n => (n : ℤ) * D.kOf b)
        from h) (by omega)) p
    dsimp only at hz
    rw [sub_add_cancel] at hz
    have hz' : IsNilpotent.exp (LaurentPolynomial.C h * LaurentPolynomial.T (-1)) *
        (G (input (e d) m)).coeff k = 0 := by
      refine (smul_eq_zero_iff_right hs).mp (LaurentPolynomial.ext fun p => (hz p).trans ?_)
      rfl
    have hn : IsNilpotent (LaurentPolynomial.C h * LaurentPolynomial.T (-1) :
        LaurentPolynomial HC) := by
      refine Commute.isNilpotent_mul_right ?_ (hnil.map LaurentPolynomial.C)
      exact (LaurentPolynomial.commute_T _ _).symm
    exact (IsNilpotent.isUnit_exp hn).mul_right_eq_zero.mp hz'
  -- the push along the substitution kernel
  let E₂ : effectiveNumericalCurveClasses Y.structureMap →+ D.Lam × ℤ :=
    (D.push.prod D.rd).comp e
  have hE₂ : ∀ d, E₂ d = (D.push (e d), D.rd (e d)) := fun d => rfl
  have hΦzero : ∀ p, p ∈ ndCone (DZc := D.DZc) → D.substitutionKernel.ker p 0 ≠ 0 → p = 0 := by
    intro p hp hk
    rw [D.substitutionKernel_ker] at hk
    have h1 := (D.kernelCoeff_ne_zero_imp hk).2
    obtain ⟨h2, h3⟩ := D.kappa_zero_zero p.1.1 (mem_ndCone.mp hp).1 p.2 h1
    refine D.substitutionKernel_hzero ((D.sourceTwist_mem p).mpr hp)
      ((D.sourceTwist_good p).mpr fun b _ => ?_) hk
    rw [h3]
    exact Nat.zero_le _
  have hsw : ∀ p, wt p = D.sourceWeight p := fun p =>
    (hwt p.1.1 p.1.2 p.2).trans (D.sourceWeight_def p).symm
  have htw : ∀ q, wt' q = D.targetWeight q := fun q =>
    (hwt' q.1.1 q.1.2 q.2).trans (D.targetWeight_def q).symm
  have hh2 : h ∈ integerDegreePart ℂ
      (fun k : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) 2 := by
    refine mem_integerDegreePart.mpr fun n hn => ?_
    have h1 := hτdeg₁ 0 0 n (by rw [hτ₁0]; exact hn)
    rw [show ((0 : D.ZG × ℤ), (0 : D.B →₀ ℕ)) = 0 from rfl, map_zero, add_zero] at h1
    exact h1
  let KT := targetCone (a := D.a) (kOf := D.kOf) (rd := D.rd)
    D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin
  have hKT : ∀ x ∈ KT, {fs : List ((D.Lam × ℤ) × (D.BW →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ KT ∧ y ≠ 0) ∧ fs.sum = x}.Finite :=
    fun x hx => targetCone_finite_lists (a := D.a) (kOf := D.kOf) (rd := D.rd)
      D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin x hx
  have g1 : ∀ d, (E₂ d, 0) ∈ KT := fun d => mem_targetCone _ _ _ _ _ |>.mpr
    ⟨D.hpushEff _ (hE₁c d), by
      have := neg_rd_le_bound_push (a := D.a) (kOf := D.kOf) (rd := D.rd)
        D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin D.hpushEff D.hpushInj (hE₁c d)
      rw [hE₂]
      exact neg_le.mp this⟩
  have g2 : ∀ x, {d | E₂ d = x}.Finite := fun x =>
    ((D.hpushFin x.1).preimage he.injOn).subset fun d hd =>
      ⟨hE₁c d, (congrArg Prod.fst hd :)⟩
  have g3 : ∀ p ∈ ndCone (DZc := D.DZc), p ≠ 0 → 0 < ndConeRank (B := D.B) (RK := D.RK) p := by
    rintro ⟨⟨y, k⟩, m⟩ hyk hp
    obtain ⟨hy, hk⟩ := mem_ndCone.mp hyk
    rw [ndConeRank_apply]
    dsimp only at hy hk ⊢
    have h1 : 0 ≤ D.RK y := by
      by_cases h : y = 0
      · rw [h, map_zero]
      · exact (D.hDZrk y hy h).le
    by_contra hc
    have h2 : D.RK y = 0 := by omega
    have h3 : k = 0 := by omega
    have h4 : m.degree = 0 := by omega
    have h5 : y = 0 := by
      by_contra h
      exact (D.hDZrk y hy h).ne' h2
    rw [Finsupp.degree_eq_zero_iff] at h4
    exact hp (by rw [h3, h4, h5]; rfl)
  have g4 : ∀ d, wt (E₁ d, 0) = 2 * numericalTangentFirstChernDegree (k := Complex)
      (X := Y.over.left) (TopologicalSpace.dim Y.over.left) d := fun d => by
    rw [hE₁, hwt, hwtZ, Finsupp.sum_zero_index, mul_zero, sub_zero, add_zero]
  have g5 : ∀ l m, Even (wt' (l, m) - m.sum fun j k => (k : ℤ) * D.θW j) := fun l m => by
    rw [show (l, m) = ((l.1, l.2), m) from rfl, hwt', add_sub_cancel_right]
    exact (hdegLam _).sub (even_two_mul _)
  have g6 : ∀ p q, p ∈ ndCone (DZc := D.DZc) → D.substitutionKernel.ker p q ≠ 0 →
      wt p = wt' q := fun p q hp hk => by
    rw [hsw, htw]
    rw [D.substitutionKernel_ker] at hk
    exact D.substitutionKernel_hwt ((D.sourceTwist_mem p).mpr hp) hk
  have g7 : ∀ d, D.substitutionKernel.hom (novikovSeries D.labelDegree (ndCone (DZc := D.DZc))
      (fun x hx => ndCone_finite_lists D.hDZrk D.hDZTop x hx) E₁ (fun _ => 1) d) =
      novikovSeries D.θW KT hKT E₂ (fun _ => 1) d := fun d => by
    have h1 := D.substitutionKernel_hev (e d) (hE₁c d) 1
    rw [novikovSeries_def, novikovSeries_def] at h1 ⊢
    exact h1
  have g8 : (0, Finsupp.single a 1) ∈ KT := (mem_targetCone _ _ _ _ _).mpr
    ⟨D.Eff.zero_mem, neg_nonpos.mpr (Int.natCast_nonneg _)⟩
  have g9 : FactorPair D.sourceTwist (integerDegreePart ℂ
      (fun k : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k))) wt s
      (fun p => if p = 0 then 0 else τ₁ p.1 p.2) (fun p => v₁ p.1 p.2) := by
    have hs' : ∀ p : (D.ZG × ℤ) × (D.B →₀ ℕ),
        ¬ (p ∈ D.sourceTwist.K ∧ D.sourceTwist.good p) →
          τ₁ p.1 p.2 = 0 ∧ v₁ p.1 p.2 = 0 := by
      intro p hp
      rw [D.sourceTwist_mem, D.sourceTwist_good, mem_ndCone] at hp
      refine hsupp₁ p.1 p.2 ?_
      by_contra h
      push Not at h
      exact hp h
    refine ⟨fun p => ?_, fun p k => ?_, fun p hp => ?_, fun p hp => (hs' p hp).2, ?_, hv₁0⟩
    · refine mem_integerDegreePart.mpr fun n hn => ?_
      dsimp only at hn
      split_ifs at hn with h0
      · exact (hn rfl).elim
      · have h1 := hτdeg₁ p.1 p.2 n hn
        exact eq_sub_of_add_eq h1
    · refine mem_integerDegreePart.mpr fun n hn => ?_
      have h1 := hvdeg₁ p.1 p.2 k n hn
      have h2 : (n : ℤ) + 2 * (k : ℤ) + wt p = 0 := h1
      omega
    · split_ifs
      · rfl
      · exact (hs' p hp).1
    · exact ite_eq_left rfl
  have hpush := OrdinaryFourierSolutionConvergentValue.push Y D.labelDegree D.θW
    (ndCone (DZc := D.DZc)) KT
    (fun x hx => ndCone_finite_lists D.hDZrk D.hDZTop x hx) hKT
    E₁ E₂ (fun d => mem_ndCone.mpr ⟨hE₁c d, le_refl (0 : ℤ)⟩) g1
    (fun d hd h0 => hd (he ((congrArg Prod.fst h0 :).trans (map_zero e).symm)))
    (fun x => Set.Subsingleton.finite fun d hd d' hd' =>
      he (congrArg Prod.fst (hd.trans hd'.symm) :))
    g2 wt (ndConeRank (RK := D.RK)) wt' g3 g4 g5
    D.substitutionKernel g6 hΦzero g7 a g8 τ₁ v₁ _ s
    (by rw [hτ₁0]; exact hh2) (by convert g9) hconv
  let σ : D.Lam × ℤ → (D.BW →₀ ℕ) → HC := fun l m =>
    if (l, m) ∈ (familyTwist D.θW KT hKT).K ∧ (familyTwist D.θW KT hKT).good (l, m) then
      ∑ p ∈ D.substitutionKernel.src (l, m), D.substitutionKernel.ker p (l, m) • τ₁ p.1 p.2 else 0
  let u : D.Lam × ℤ → (D.BW →₀ ℕ) → Polynomial HC := fun l m =>
    if (l, m) ∈ (familyTwist D.θW KT hKT).K ∧ (familyTwist D.θW KT hKT).good (l, m) then
      ∑ p ∈ D.substitutionKernel.src (l, m), D.substitutionKernel.ker p (l, m) • v₁ p.1 p.2 else 0
  have hsrc : ∀ (q : (D.Lam × ℤ) × (D.BW →₀ ℕ)),
      (q ∈ (familyTwist D.θW KT hKT).K ∧ (familyTwist D.θW KT hKT).good q) →
      ∀ p ∈ D.substitutionKernel.src q, p.1.1 ∈ D.DZc ∧ wt p = wt' q ∧
        q.1.2 = D.rd p.1.1 + p.1.2 - p.2.sum (fun b n => (n : ℤ) * D.kOf b) := by
    intro q hq p hp
    obtain ⟨h1, -, h2⟩ := (D.mem_substitutionKernel_src hq p).mp hp
    refine ⟨h1.1, g6 p q (mem_ndCone.mpr h1) h2, ?_⟩
    rw [D.substitutionKernel_ker_ite] at h2
    by_contra h3
    exact h2 (ite_eq_right h3)
  have hzero : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] (F : (D.ZG × ℤ) × (D.B →₀ ℕ) → V),
      ((0 : (D.Lam × ℤ) × (D.BW →₀ ℕ)) ∈ D.targetTwist.K ∧ D.targetTwist.good 0) →
      ∑ p ∈ D.substitutionKernel.src 0, D.substitutionKernel.ker p 0 • F p = F 0 := by
    intro V _ _ F h0
    have hk1 : D.substitutionKernel.ker 0 0 = 1 := by
      rw [D.substitutionKernel.ker_zero 0 h0.1 h0.2, ite_eq_left rfl]
    rw [Finset.sum_eq_single 0, hk1, one_smul]
    · intro p hp hp0
      obtain ⟨h1, -, h2⟩ := (D.mem_substitutionKernel_src h0 p).mp hp
      exact absurd (hΦzero p (mem_ndCone.mpr h1) h2) hp0
    · intro h
      refine absurd ((D.mem_substitutionKernel_src h0 0).mpr
        ⟨⟨D.DZc.zero_mem, le_refl (0 : ℤ)⟩, fun b _ => Nat.zero_le _, ?_⟩) h
      rw [hk1]
      exact one_ne_zero
  have hg0 : D.targetTwist.good 0 := (D.targetTwist_good 0).mpr fun j _ => Nat.zero_le _
  refine ⟨σ, u, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x m hx
    have hq : ¬ ((x, m) ∈ (familyTwist D.θW KT hKT).K ∧
        (familyTwist D.θW KT hKT).good (x, m)) := by
      rintro ⟨h1, h2⟩
      rcases hx with hx | ⟨j, hj, hj'⟩
      · exact hx ((mem_targetCone _ _ _ _ _).mp ((D.targetTwist_mem _).mp h1)).1
      · exact absurd ((D.targetTwist_good _).mp h2 j hj) (not_le.mpr hj')
    exact ⟨ite_eq_right hq, ite_eq_right hq⟩
  · intro x m n hn
    have h1 : σ x m ∈ integerDegreePart ℂ
        (fun k : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) (2 - wt' (x, m)) := by
      dsimp only [σ]
      split_ifs with hq
      · refine Submodule.sum_mem _ fun p hp => Submodule.smul_mem _ _
          (mem_integerDegreePart.mpr fun n hn => ?_)
        rw [← (hsrc _ hq p hp).2.1]
        exact eq_sub_of_add_eq (hτdeg₁ p.1 p.2 n hn)
      · exact Submodule.zero_mem _
    have h2 := mem_integerDegreePart.mp h1 n hn
    rw [show (x, m) = ((x.1, x.2), m) from rfl, hwt'] at h2
    linarith
  · intro x m k n hn
    have h1 : (u x m).coeff k ∈ integerDegreePart ℂ
        (fun k : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) (- wt' (x, m) - 2 * k) := by
      dsimp only [u]
      split_ifs with hq
      · rw [Polynomial.finsetSum_coeff]
        refine Submodule.sum_mem _ fun p hp => ?_
        rw [Polynomial.coeff_smul]
        refine Submodule.smul_mem _ _ (mem_integerDegreePart.mpr fun n hn => ?_)
        rw [← (hsrc _ hq p hp).2.1]
        have h3 : (n : ℤ) + 2 * (k : ℤ) + wt p = 0 := hvdeg₁ p.1 p.2 k n hn
        linarith
      · rw [Polynomial.coeff_zero]
        exact Submodule.zero_mem _
    have h2 := mem_integerDegreePart.mp h1 n hn
    rw [show (x, m) = ((x.1, x.2), m) from rfl, hwt'] at h2
    linarith
  · intro k hk
    by_cases h0 : k = 0
    · subst h0
      have hq : (0 : (D.Lam × ℤ) × (D.BW →₀ ℕ)) ∈ D.targetTwist.K ∧ D.targetTwist.good 0 :=
        ⟨(D.zero_mem_targetTwist_iff 0).mpr le_rfl, hg0⟩
      refine (ite_eq_left hq).trans ((hzero (fun p => τ₁ p.1 p.2) hq).trans ?_)
      rw [ite_eq_left rfl]
      exact hτ₁0
    · rw [ite_eq_right h0]
      exact ite_eq_right fun hq => h0 (le_antisymm hk ((D.zero_mem_targetTwist_iff k).mp hq.1))
  · intro k hk
    by_cases h0 : k = 0
    · subst h0
      have hq : (0 : (D.Lam × ℤ) × (D.BW →₀ ℕ)) ∈ D.targetTwist.K ∧ D.targetTwist.good 0 :=
        ⟨(D.zero_mem_targetTwist_iff 0).mpr le_rfl, hg0⟩
      refine (ite_eq_left hq).trans ((hzero (fun p => v₁ p.1 p.2) hq).trans ?_)
      rw [ite_eq_left rfl]
      exact hv₁0
    · rw [ite_eq_right h0]
      exact ite_eq_right fun hq => h0 (le_antisymm hk ((D.zero_mem_targetTwist_iff k).mp hq.1))
  · refine Eq.mp (congrArg (fun t => OrdinaryFourierSolutionConvergentValue Y D.θW
      (fun d => (D.push (e d), D.rd (e d))) σ u t) ?_) hpush
    funext l m z
    by_cases hq : (l, m) ∈ (familyTwist D.θW KT hKT).K ∧ (familyTwist D.θW KT hKT).good (l, m)
    · rw [ite_eq_left hq, D.sum_coeff_eq_sum_src G hG series input hinput hbridge hodd horder hlow
        (l, m) hq, Finset.mul_sum, Finset.smul_sum, AddMonoidAlgebra.coeff_sum,
        Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨h1, -, h2⟩ := hsrc _ hq p hp
      obtain ⟨x, hx, hx1, hx2⟩ := hιr p.1 h1
      rw [← hx, hι.extend_apply, hx1, hx2, mul_smul_comm, smul_comm s]
      have h3 : p.1.2 + (D.rd p.1.1 - p.2.sum fun b n => (n : ℤ) * D.kOf b) = l.2 := by
        rw [show l.2 = _ from h2]; ring
      rw [h3, show (ι x).1 = p.1.1 from hx1]
      exact (AddMonoidAlgebra.coeff_smul_apply _ _ _).symm
    · rw [ite_eq_right hq, D.sum_coeff_eq_zero_of_not_mem G hG series input hinput hbridge hseries
        horder hlow (l, m) hq, mul_zero, smul_zero]
      rfl

end HodgeAtoms
