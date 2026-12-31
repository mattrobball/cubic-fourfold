module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_family
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.value_series
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star.sign_in.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_blocks
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.quantum.right_linear
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.product.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_sum
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.support
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.value_reduction
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Tactic.Ring

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

set_option quotPrecheck false

variable (Y : SmoothProjectiveComplexVariety) {L J : Type} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (A : AddSubmonoid (L × (J →₀ ℕ)))
    (hAfinite : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (hexpFibFinite : ∀ x : L, {d | exponent d = x}.Finite)
    (hexpMem : ∀ d, (exponent d, 0) ∈ A)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hτsupp : ∀ l m, (l, m) ∉ A → τ l m = 0)
    (hvsupp : ∀ l m, (l, m) ∉ A → v l m = 0)
    (hτ00 : τ 0 0 = 0)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (hb : ∀ i, ∃ x, b i = DirectSum.of _ (deg i) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)

/-- The coordinates of the bulk point. -/
local notation "xc" => fun (i : Fin N) (s : L × (J →₀ ℕ)) => b.repr (τ s.1 s.2) i
/-- The coordinates of the section. -/
local notation "wc" => fun (k : ℕ) (t : Fin N) (s : L × (J →₀ ℕ)) =>
  b.repr ((v s.1 s.2).coeff k) t
/-- The structure constants of the quantum product. -/
local notation "Qc" => fun (i t : Fin N)
    (p : effectiveNumericalCurveClasses Y.structureMap × (Fin N →₀ ℕ)) (o : Fin N) =>
  b.repr (bulkProdOrd Y b (fun k => decide (deg k % 2 = 1)) B cor
    (b i) (decide (deg i % 2 = 1)) (b t) p.1 p.2) o

include hexpFibFinite hexpMem hτsupp hvsupp hτ00 hIn in
/-- The coordinates of the star product `ζ ⋆_τ v` are the coefficients of the products of the lifted
section, the lifted family `ζ` and the class monomials, summed against the structure constants. The
signs of the passage of `ζ` past the background blocks and past the odd classes cancel (`hσ`). -/
theorem repr_bulkStarFamily (c : J →₀ ℕ) (n : ℕ) (t : ℤ)
    (ζ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hζ : ∀ l m, (l, m + n • c) ∉ A → ζ l m = 0) (σ : (J →₀ ℕ) → ℂ)
    (hσ : ∀ (ψ φ : L × (J →₀ ℕ)) (Λ : List (L × (J →₀ ℕ))) (P : Fin N →₀ ℕ),
      (P.toMultiset.sort (· ≤ ·)).length = Λ.length →
      ((Λ.zip (P.toMultiset.sort (· ≤ ·))).map fun p => b.repr (τ p.1.1 p.1.2) p.2).prod ≠ 0 →
      bulkStarFamilySign theta t deg ψ φ Λ P = bulkStarSignIn theta ψ φ Λ * σ ψ.2)
    (k : ℕ) (o : Fin N) (l : L) (m : J →₀ ℕ) (hm : ∀ j, Odd (theta j) → m j ≤ 1) :
    b.repr ((bulkStarFamily Y theta exponent character b deg B cor τ t ζ v l m).coeff k) o =
      ∑ᶠ q : Fin N × Fin N × (effectiveNumericalCurveClasses Y.structureMap × (Fin N →₀ ℕ)),
        Qc q.2.1 q.1 q.2.2 o *
          (bulkLift theta A hAfinite c 0 (fun s => σ s.2 * b.repr ((v s.1 s.2).coeff k) q.1) *
            bulkLift theta A hAfinite c n (fun s => b.repr (ζ s.1 s.2) q.2.1) *
            bulkClassMonomial theta A hAfinite c exponent character xc q.2.2).coeff ((l, n), m) := by
  let C := effectiveNumericalCurveClasses Y.structureMap
  let X := L × (J →₀ ℕ)
  have hxA : ∀ (i : Fin N) (s : X), s ∉ A → b.repr (τ s.1 s.2) i = 0 := fun i s hs => by
    rw [hτsupp s.1 s.2 hs, map_zero, Finsupp.zero_apply]
  have hx0 : ∀ i : Fin N, b.repr (τ (0 : X).1 (0 : X).2) i = 0 := fun i => by
    rw [Prod.fst_zero, Prod.snd_zero, hτ00, map_zero, Finsupp.zero_apply]
  let u : Fin N → X → ℂ := fun t s => σ s.2 * b.repr ((v s.1 s.2).coeff k) t
  let y : Fin N → X → ℂ := fun i s => b.repr (ζ s.1 s.2) i
  have hu : ∀ t s, s ∉ A → u t s = 0 := fun t s hs => by
    show _ * b.repr ((v s.1 s.2).coeff k) t = 0
    rw [hvsupp s.1 s.2 hs, Polynomial.coeff_zero, map_zero, Finsupp.zero_apply, mul_zero]
  have hy : ∀ i (s : X), (s.1, s.2 + n • c) ∉ A → y i s = 0 := fun i s hs => by
    show b.repr (ζ s.1 s.2) i = 0
    rw [hζ _ _ hs, map_zero, Finsupp.zero_apply]
  have hblk := bulkStarBlocks_finite (I := Fin N) A hAfinite exponent (n • c) hexpFibFinite hexpMem l m
  -- the common summand
  let Z := C × X × X × List X × (Fin N →₀ ℕ) × Fin N
  let G : Z × Fin N → ℂ := fun z =>
    if (exponent z.1.1, 0) + z.1.2.1 + z.1.2.2.1 + z.1.2.2.2.1.sum = (l, m) ∧
        (z.1.2.2.2.2.1.toMultiset.sort (· ≤ ·)).length = z.1.2.2.2.1.length then
      Qc z.1.2.2.2.2.2 z.2 (z.1.1, z.1.2.2.2.2.1) o * (character z.1.1 *
        (((bulkKoszulSign theta (((z.1.2.1 :: z.1.2.2.1 :: z.1.2.2.2.1).flatMap fun x =>
            x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
          (u z.2 z.1.2.1 * y z.1.2.2.2.2.2 z.1.2.2.1) *
          ((z.1.2.2.2.1.zip (z.1.2.2.2.2.1.toMultiset.sort (· ≤ ·))).map fun p =>
            b.repr (τ p.1.1 p.1.2) p.2).prod))
    else 0
  let S := Fin N × Fin N × (C × (Fin N →₀ ℕ))
  let R := X × X × List X
  let E : S × R ≃ Z × Fin N :=
    { toFun := fun q => ((q.1.2.2.1, q.2.1, q.2.2.1, q.2.2.2, q.1.2.2.2, q.1.2.1), q.1.1)
      invFun := fun z => ((z.2, z.1.2.2.2.2.2, (z.1.1, z.1.2.2.2.2.1)),
        (z.1.2.1, z.1.2.2.1, z.1.2.2.2.1))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hGE : (Function.support fun q => G (E q)).Finite := by
    refine (((Set.finite_univ (α := Fin N × Fin N)).prod
      hblk).image
        fun q => ((q.1.1, q.1.2, q.2.1), q.2.2)).subset fun q hq => ?_
    refine ⟨((q.1.1, q.1.2.1), (q.1.2.2, q.2)), ⟨Set.mem_univ _, ?_⟩, rfl⟩
    have hc : (exponent q.1.2.2.1, 0) + q.2.1 + q.2.2.1 + q.2.2.2.sum = (l, m) ∧
        (q.1.2.2.2.toMultiset.sort (· ≤ ·)).length = q.2.2.2.length := by
      by_contra hc
      exact hq (if_neg hc)
    have hval := fun h0 => hq ((if_pos hc).trans h0)
    have h1 := right_ne_zero_of_mul (right_ne_zero_of_mul hval)
    have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul h1)
    exact ⟨hc, by_contra fun h => left_ne_zero_of_mul h2 (hu _ _ h),
      by_contra fun h => right_ne_zero_of_mul h2 (hy _ _ h),
      bulkZip_ne_zero_mem A (fun i s => b.repr (τ s.1 s.2) i) hxA hx0 _ _ hc.2
        (right_ne_zero_of_mul h1)⟩
  have hG : (Function.support G).Finite := by
    refine (hGE.image E).subset fun z hz => ⟨E.symm z, ?_, E.apply_symm_apply z⟩
    show G (E (E.symm z)) ≠ 0
    rw [E.apply_symm_apply]
    exact hz
  -- the right side
  have hR : (∑ᶠ q : Fin N × Fin N × (C × (Fin N →₀ ℕ)), Qc q.2.1 q.1 q.2.2 o *
      (bulkLift theta A hAfinite c 0 (u q.1) * bulkLift theta A hAfinite c n (y q.2.1) *
        bulkClassMonomial theta A hAfinite c exponent character xc q.2.2).coeff ((l, n), m)) =
      ∑ᶠ z, G z := by
    rw [← finsum_comp_equiv E, finsum_curry (fun q => G (E q)) hGE]
    refine finsum_congr fun q => ?_
    refine Eq.trans (congrArg (_ * ·) (bulkStarTerm_coeff theta A hAfinite exponent character
      (fun i s => b.repr (τ s.1 s.2) i) c n hexpFibFinite hexpMem hxA hx0 (u q.1) (y q.2.1) (hu _) (hy _)
      q.2.2.1 q.2.2.2 l m hm)) ?_
    rw [← smul_eq_mul, smul_finsum]
    refine finsum_congr fun r => ?_
    by_cases hc : (exponent q.2.2.1, 0) + r.1 + r.2.1 + r.2.2.sum = (l, m) ∧
        (q.2.2.2.toMultiset.sort (· ≤ ·)).length = r.2.2.length
    · rw [if_pos hc, smul_eq_mul]
      exact (if_pos hc).symm
    · rw [if_neg hc, smul_zero]
      exact (if_neg hc).symm
  -- the left side
  let Φ : Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →+ ℂ :=
    (Finsupp.applyAddHom o).comp (b.repr.toLinearMap.toAddMonoidHom.comp
      (Polynomial.lcoeff (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) k).toAddMonoidHom)
  have hΦ : ∀ p, Φ p = b.repr (p.coeff k) o := fun p => rfl
  have hfin : (Function.support fun s : C × X × X × List X × (Fin N →₀ ℕ) × Fin N × ℕ =>
      if (exponent s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.1.sum = (l, m) ∧
          (s.2.2.2.2.1.toMultiset.sort (· ≤ ·)).length = s.2.2.2.1.length then
        (character s.1 * bulkStarFamilySign theta t deg s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 *
          ((s.2.2.2.1.zip (s.2.2.2.2.1.toMultiset.sort (· ≤ ·))).map
            fun p => (b.repr (τ p.1.1 p.1.2)) p.2).prod *
          (b.repr (ζ s.2.2.1.1 s.2.2.1.2)) s.2.2.2.2.2.1) •
          Polynomial.monomial s.2.2.2.2.2.2
            (bulkProdOrd Y b (fun t => decide (deg t % 2 = 1)) B cor
              (b s.2.2.2.2.2.1) (decide (deg s.2.2.2.2.2.1 % 2 = 1))
              ((v s.2.1.1 s.2.1.2).coeff s.2.2.2.2.2.2) s.1 s.2.2.2.2.1)
      else 0).Finite := by
    obtain ⟨K, hK⟩ := (hblk.image fun q => (v q.2.1.1 q.2.1.2).natDegree).bddAbove
    refine ((hblk.prod ((Set.finite_univ (α := Fin N)).prod (Set.finite_Iic K))).image
      fun q => (q.1.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2, q.1.1.2, q.2.1, q.2.2)).subset ?_
    rintro ⟨d, ψ, φ, Λ, P, i, k'⟩ hs
    have hc : (exponent d, 0) + ψ + φ + Λ.sum = (l, m) ∧
        (P.toMultiset.sort (· ≤ ·)).length = Λ.length := by
      by_contra hc
      exact hs (if_neg hc)
    have hval := fun h0 => hs ((if_pos hc).trans h0)
    have h1 := left_ne_zero_of_smul hval
    have hco : (v ψ.1 ψ.2).coeff k' ≠ 0 := fun h0 => right_ne_zero_of_smul hval (by
      rw [h0, bulkProdOrd_eq_zero_of_right_zero Y b deg B cor hIn, map_zero])
    have hmem : ((d, P), (ψ, φ, Λ)) ∈ {q : (C × (Fin N →₀ ℕ)) × (X × X × List X) |
        ((exponent q.1.1, 0) + q.2.1 + q.2.2.1 + q.2.2.2.sum = (l, m) ∧
          (q.1.2.toMultiset.sort (· ≤ ·)).length = q.2.2.2.length) ∧
        q.2.1 ∈ A ∧ (q.2.2.1.1, q.2.2.1.2 + n • c) ∈ A ∧ ∀ y ∈ q.2.2.2, y ∈ A ∧ y ≠ 0} :=
      ⟨hc, by_contra fun h => hco (by rw [hvsupp _ _ h, Polynomial.coeff_zero]),
        by_contra fun h => right_ne_zero_of_mul h1 (hy i φ h),
        bulkZip_ne_zero_mem A (fun i s => b.repr (τ s.1 s.2) i) hxA hx0 _ _ hc.2
          (right_ne_zero_of_mul (left_ne_zero_of_mul h1))⟩
    exact ⟨(((d, P), (ψ, φ, Λ)), (i, k')), ⟨hmem, Set.mem_univ _,
      (Polynomial.le_natDegree_of_ne_zero hco).trans (hK (Set.mem_image_of_mem _ hmem))⟩, rfl⟩
  let ι : Z → C × X × X × List X × (Fin N →₀ ℕ) × Fin N × ℕ :=
    fun z => (z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2, k)
  have hι : Function.Injective ι := by
    rintro ⟨z1, z2, z3, z4, z5, z6⟩ ⟨z1', z2', z3', z4', z5', z6'⟩ h
    simp only [ι, Prod.mk.injEq, and_true] at h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    rw [h1, h2, h3, h4, h5, h6]
  refine Eq.trans ?_ hR.symm
  rw [← hΦ, bulkStarFamily_def, Φ.map_finsum hfin, finsum_eq_finsum_comp_of_support ι hι _ ?_,
    finsum_curry G hG]
  swap
  · rintro ⟨d, ψ, φ, Λ, P, i, k'⟩ hne
    refine ⟨(d, ψ, φ, Λ, P, i), ?_⟩
    have hk : k' = k := by
      by_contra hk
      refine hne ?_
      dsimp only
      split_ifs with hc
      · rw [hΦ, Polynomial.coeff_smul, Polynomial.coeff_monomial, Finsupp.single_apply, if_neg hk, smul_zero, map_zero,
          Finsupp.zero_apply]
      · exact map_zero Φ
    show (d, ψ, φ, Λ, P, i, k) = _
    rw [hk]
  refine finsum_congr fun z => ?_
  rw [finsum_eq_sum_of_fintype]
  obtain ⟨d, ψ, φ, Λ, P, i⟩ := z
  dsimp only [ι]
  by_cases hc : (exponent d, 0) + ψ + φ + Λ.sum = (l, m) ∧
      (P.toMultiset.sort (· ≤ ·)).length = Λ.length
  swap
  · rw [if_neg hc, map_zero]
    exact (Finset.sum_eq_zero fun t _ => if_neg hc).symm
  rw [if_pos hc, hΦ, Polynomial.coeff_smul, Polynomial.coeff_monomial, Finsupp.single_eq_same, map_smul,
    Finsupp.smul_apply, bulkProdOrd_right_sum Y B cor hIn b _ (b i) _ ((v ψ.1 ψ.2).coeff k) d P,
    map_sum, Finsupp.finsetSum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => Eq.trans ?_ (if_pos hc).symm
  dsimp only [u, y]
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  by_cases hz : ((Λ.zip (P.toMultiset.sort (· ≤ ·))).map fun p => b.repr (τ p.1.1 p.1.2) p.2).prod = 0
  · rw [hz]
    ring
  · rw [hσ ψ φ Λ P hc.2 hz, bulkStarSignIn_def]
    ring

end HodgeAtoms
