module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.laurent_fourier_comparison
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Finsupp.Antidiagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.scalar_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.enumeration_exponent
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight.api
import HodgeAtoms.Nodes.«def».iritani.laurent_fourier_comparison.api

/-!
A linear combination, over the cone-bulk completion, of finitely many completed Fourier columns is
related by the Laurent comparison to the same combination of the columns of the base and of the
centers.
-/

public section

open scoped TensorProduct DirectSum
namespace HodgeAtoms.BlowupCoefficientRings

local notation "Idx[" d "]" => (({a // Even (d a)} →₀ ℕ) × Finset {a // Odd (d a)})

/-- Every finite family of elements of the cone-bulk completion, with coefficients in the ring
`H`, has a family of polynomials in `z`, supported at the curve classes and bulk monomials. -/
theorem exists_sectionFamily
    {S M : Type} [CommRing S] [Algebra ℂ S] [AddCommMonoid M]
    {GS : ℤ → Submodule ℂ S} {degM : M →+ ℤ} {wtM : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wtM d)
    (coeffS : ℕ → ℤ → S →ₗ[ℂ] ℂ) (hfinz : ∀ s k, {z | coeffS z k s ≠ 0}.Finite)
    {L N H K : Type} [Ring H] [Algebra ℂ H] [Fintype K] (val : M → L)
    (hval : Function.Injective val) (E : Idx[d] → N) (hE : Function.Injective E)
    (sgn : Idx[d] → ℤ) (b : K → H) (y : K → coneBulkCompletedAlgebra data) :
    ∃ v : L × ℤ → N → Polynomial H,
      (∀ β ν z k, (v (val β, k) (E ν)).coeff z =
        sgn ν • ∑ i, coeffS z k (coneBulkCoefficient data β ν (y i)) • b i) ∧
      ∀ l m, v l m ≠ 0 → l.1 ∈ Set.range val ∧ m ∈ Set.range E := by
  classical
  let c (β : M) (ν : Idx[d]) (k : ℤ) (z : ℕ) : H :=
    sgn ν • ∑ i, coeffS z k (coneBulkCoefficient data β ν (y i)) • b i
  let B (β : M) (ν : Idx[d]) (k : ℤ) : Finset ℕ :=
    Finset.univ.biUnion fun i => (hfinz (coneBulkCoefficient data β ν (y i)) k).toFinset
  have hB : ∀ β ν k z, z ∉ B β ν k → c β ν k z = 0 := by
    intro β ν k z hz
    refine (congrArg (sgn ν • ·) (Finset.sum_eq_zero fun i _ => ?_)).trans (smul_zero _)
    have h0 : coeffS z k (coneBulkCoefficient data β ν (y i)) = 0 := by
      by_contra h
      exact hz (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (Set.Finite.mem_toFinset _).mpr h⟩)
    rw [h0, zero_smul]
  let v : L × ℤ → N → Polynomial H := fun l m =>
    if h : (∃ β, val β = l.1) ∧ ∃ ν, E ν = m then
      ∑ z ∈ B h.1.choose h.2.choose l.2, Polynomial.monomial z (c h.1.choose h.2.choose l.2 z)
    else 0
  refine ⟨v, fun β ν z k => ?_, fun l m h => ?_⟩
  · have h : (∃ β', val β' = (val β, k).1) ∧ ∃ ν', E ν' = E ν := ⟨⟨β, rfl⟩, ⟨ν, rfl⟩⟩
    have h1 : h.1.choose = β := hval h.1.choose_spec
    have h2 : h.2.choose = ν := hE h.2.choose_spec
    simp only [v, dite_eq_left h, h1, h2, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Finsupp.single_apply]
    rw [Finset.sum_ite_eq' (B β ν k) z (fun z => c β ν k z)]
    split_ifs with hz
    · rfl
    · exact (hB β ν k z hz).symm
  · by_contra hn
    exact h (dite_eq_right (c := (∃ β, val β = l.1) ∧ ∃ ν, E ν = m) hn)

/-- Two families supported at the curve classes and bulk monomials are equal when their
coefficients there agree. -/
theorem sectionFamily_ext {M I L N H : Type} [Semiring H] (val : M → L) (E : I → N)
    (v v' : L × ℤ → N → Polynomial H)
    (h0 : ∀ l m, v l m ≠ 0 → l.1 ∈ Set.range val ∧ m ∈ Set.range E)
    (h0' : ∀ l m, v' l m ≠ 0 → l.1 ∈ Set.range val ∧ m ∈ Set.range E)
    (h : ∀ β ν z k, (v (val β, k) (E ν)).coeff z = (v' (val β, k) (E ν)).coeff z) : v = v' := by
  funext l m
  by_cases hl : l.1 ∈ Set.range val ∧ m ∈ Set.range E
  · obtain ⟨l0, k⟩ := l
    obtain ⟨⟨β, hβ⟩, ν, hν⟩ := hl
    simp only at hβ
    subst hβ hν
    exact Polynomial.ext fun z => h β ν z k
  · rw [not_not.mp fun hn => hl (h0 l m hn), not_not.mp fun hn => hl (h0' l m hn)]

/-- Let finitely many completed points `t i` be given whose Fourier coefficients, on the blowup, on
the base and on the centers, are the families of columns `AT i`, `AX i` and `AZ a i` over the
cone-bulk completion. For scalars `g i` of the complementary weights, the families of the
combinations `∑ g i * AT i`, `∑ g i * AX i` and `∑ g i * AZ a i` are related by the Laurent
comparison. -/
theorem laurentFourierComparison_of_columns
    {S M : Type} [CommRing S] [Algebra ℂ S] [AddCommMonoid M] [Finset.HasAntidiagonal M]
    {GS : ℤ → Submodule ℂ S} {degM : M →+ ℤ} {wtM : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wtM d)
    (coeffS : ℕ → ℤ → S →ₗ[ℂ] ℂ)
    (hS : ∀ (x y : S) (z : ℕ) (k : ℤ),
      (Function.support fun a : ℤ => ∑ q ∈ Finset.antidiagonal z,
        coeffS q.1 a x * coeffS q.2 (k - a) y).Finite ∧
      coeffS z k (x * y) = ∑ᶠ a : ℤ, ∑ q ∈ Finset.antidiagonal z,
        coeffS q.1 a x * coeffS q.2 (k - a) y)
    (hbd : ∀ s : S, ∃ b : ℤ, ∀ a < b, ∀ z, coeffS z a s = 0)
    (hfinz : ∀ s k, {z | coeffS z k s ≠ 0}.Finite)
    {L J : Type} [AddCommMonoid L] [LinearOrder J]
    (val : M → L) (hval : Function.Injective val)
    (hvadd : ∀ x y : M, val (x + y) = val x + val y)
    (e : {a : ℕ // 0 < a} ≃ J) (θ : J → ℤ) (hθ : ∀ n, Odd (θ (e n)) ↔ Odd (d n))
    (E : Idx[d] → J →₀ ℕ) (hE : ∀ ν, E ν = ν.1.sum (fun n m => Finsupp.single (e n.val) m) +
      ∑ n ∈ ν.2, Finsupp.single (e n.val) 1)
    (sgn : Idx[d] → ℤ) (hsgn : ∀ ν, sgn ν =
      bulkKoszulSign θ ((ν.2.sort (· ≤ ·)).map (fun n => e n.val)).get)
    (deg : L × ℤ → ℤ) (allowed : Set (L × ℤ)) (hallowed : ∀ l, l ∈ allowed ↔ l.1 ∈ Set.range val)
    {V Ft FX FZ : Type} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace Ft] [TopologicalSpace FX] [TopologicalSpace FZ]
    {G : Σ' (carrier : ℤ → Submodule ℂ V) (levels : ∀ w, ℕ → Submodule ℂ (carrier w)),
      ∀ w, Antitone (levels w)}
    {XT : ℤ → Submodule ℂ (L × ℤ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing Ft ℂ))}
    {XB : ℤ → Submodule ℂ (L × ℤ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing FX ℂ))}
    {ZB : ℤ → Submodule ℂ (L × ℤ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing FZ ℂ))} {r : ℕ}
    (maps : FourierProjectionMaps G XT XB ZB r) (substitution : L × ℤ → L × ℤ)
    {K IT IX IZ : Type} [Fintype K] [Fintype IT] [Fintype IX] [Fintype IZ]
    (bT : IT → OrdinaryCohomologyRing Ft ℂ) (bX : IX → OrdinaryCohomologyRing FX ℂ)
    (bZ : IZ → OrdinaryCohomologyRing FZ ℂ)
    (u : K → ℤ) (t : ∀ i, (TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 (u i)) (G.2.1 (u i))
      (G.2.2 (u i))).lim)
    (a : K → L × ℤ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing Ft ℂ))
    (ha : ∀ i, FourierCoefficientReindex substitution (maps.blowup (u i) (t i)).val (a i))
    (AT : K → IT → coneBulkCompletedAlgebra data) (AX : K → IX → coneBulkCompletedAlgebra data)
    (AZ : Fin (r - 1) → K → IZ → coneBulkCompletedAlgebra data)
    (hT : ∀ i β ν z k, (a i (val β, k) (E ν)).coeff z =
      sgn ν • ∑ j, coeffS z k (coneBulkCoefficient data β ν (AT i j)) • bT j)
    (hX : ∀ i β ν z k, ((maps.base (u i) (t i)).val (val β, k) (E ν)).coeff z =
      sgn ν • ∑ j, coeffS z k (coneBulkCoefficient data β ν (AX i j)) • bX j)
    (hZ : ∀ c i β ν z k, ((maps.center c (u i) (t i)).val (val β, k) (E ν)).coeff z =
      sgn ν • ∑ j, coeffS z k (coneBulkCoefficient data β ν (AZ c i j)) • bZ j)
    (hT0 : ∀ i l m, a i l m ≠ 0 → l.1 ∈ Set.range val ∧ m ∈ Set.range E)
    (hX0 : ∀ i l m, (maps.base (u i) (t i)).val l m ≠ 0 → l.1 ∈ Set.range val ∧ m ∈ Set.range E)
    (hZ0 : ∀ c i l m, (maps.center c (u i) (t i)).val l m ≠ 0 →
      l.1 ∈ Set.range val ∧ m ∈ Set.range E)
    (w : ℤ) (g : K → coneBulkCompletedAlgebra data)
    (hg : ∀ i β ν z k, coeffS z k (coneBulkCoefficient data β ν (g i)) ≠ 0 →
      deg (val β, k) + (E ν).sum (fun j m => (m : ℤ) * θ j) + 2 * (z : ℤ) = w - u i)
    (vT : L × ℤ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing Ft ℂ))
    (vX : L × ℤ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing FX ℂ))
    (vZ : Fin (r - 1) → L × ℤ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing FZ ℂ))
    (hvT : ∀ β ν z k, (vT (val β, k) (E ν)).coeff z =
      sgn ν • ∑ j, coeffS z k (coneBulkCoefficient data β ν (∑ i, g i * AT i j)) • bT j)
    (hvX : ∀ β ν z k, (vX (val β, k) (E ν)).coeff z =
      sgn ν • ∑ j, coeffS z k (coneBulkCoefficient data β ν (∑ i, g i * AX i j)) • bX j)
    (hvZ : ∀ c β ν z k, (vZ c (val β, k) (E ν)).coeff z =
      sgn ν • ∑ j, coeffS z k (coneBulkCoefficient data β ν (∑ i, g i * AZ c i j)) • bZ j)
    (hvT0 : ∀ l m, vT l m ≠ 0 → l.1 ∈ Set.range val ∧ m ∈ Set.range E)
    (hvX0 : ∀ l m, vX l m ≠ 0 → l.1 ∈ Set.range val ∧ m ∈ Set.range E)
    (hvZ0 : ∀ c l m, vZ c l m ≠ 0 → l.1 ∈ Set.range val ∧ m ∈ Set.range E) :
    LaurentFourierComparison maps substitution allowed deg θ w vT vX vZ := by
  have hEinj : Function.Injective E := by
    have h := enumerationExponent_injective d e
    exact fun ν ν' h' => h (by simpa only [hE] using h')
  have hle : ∀ ν j, Odd (θ j) → E ν j ≤ 1 := by
    intro ν j hj
    obtain ⟨n, rfl⟩ := e.surjective j
    exact (mem_range_enumerationExponent_iff d e (E ν)).mp ⟨ν, (hE ν).symm⟩ n ((hθ n).mp hj)
  -- The families of the scalars.
  have hσ : ∀ i, ∃ σ : L × ℤ → (J →₀ ℕ) → Polynomial ℂ,
      (∀ β ν z k, (σ (val β, k) (E ν)).coeff z =
        (sgn ν : ℂ) * coeffS z k (coneBulkCoefficient data β ν (g i))) ∧
      ∀ l m, σ l m ≠ 0 → l.1 ∈ Set.range val ∧ m ∈ Set.range E := by
    intro i
    obtain ⟨σ, h1, h2⟩ := exists_sectionFamily data coeffS hfinz val hval E hEinj sgn
      (fun _ : Unit => (1 : ℂ)) (fun _ => g i)
    refine ⟨σ, fun β ν z k => (h1 β ν z k).trans ?_, h2⟩
    simp [zsmul_eq_mul]
  choose σ hσ hσ0 using hσ
  -- One summand and the combination of all of them, for any of the targets.
  have hpart : ∀ {H I : Type} [Ring H] [Algebra ℂ H] [Fintype I] (b : I → H)
      (A : K → I → coneBulkCompletedAlgebra data) (v : K → L × ℤ → (J →₀ ℕ) → Polynomial H)
      (out : L × ℤ → (J →₀ ℕ) → Polynomial H),
      (∀ i β ν z k, (v i (val β, k) (E ν)).coeff z =
        sgn ν • ∑ j, coeffS z k (coneBulkCoefficient data β ν (A i j)) • b j) →
      (∀ i l m, v i l m ≠ 0 → l.1 ∈ Set.range val ∧ m ∈ Set.range E) →
      (∀ β ν z k, (out (val β, k) (E ν)).coeff z =
        sgn ν • ∑ j, coeffS z k (coneBulkCoefficient data β ν (∑ i, g i * A i j)) • b j) →
      (∀ l m, out l m ≠ 0 → l.1 ∈ Set.range val ∧ m ∈ Set.range E) →
      ∃ q : K → L × ℤ → (J →₀ ℕ) → Polynomial H,
        (∀ i, FourierChamberScalarAction θ (σ i) (v i) (q i)) ∧ out = ∑ i, q i := by
    intro H I _ _ _ b A v out hv hv0 hout hout0
    choose q hq hq0 using fun i => exists_sectionFamily data coeffS hfinz val hval E hEinj sgn b
      (fun j => g i * A i j)
    refine ⟨q, fun i => coneBulk_mul_scalarAction data coeffS hS hbd val hval hvadd e θ hθ E hE sgn
      hsgn b (g i) (A i) (σ i) (v i) (q i) (hσ i) (hv i) (hq i) (hσ0 i) (hv0 i) (hq0 i), ?_⟩
    refine sectionFamily_ext val E _ _ hout0 (fun l m h => ?_) fun β ν z k => ?_
    · simp only [Finset.sum_apply] at h
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      exact hq0 i l m hi
    · rw [hout, Finset.sum_apply, Finset.sum_apply, Polynomial.finsetSum_coeff,
        Finset.sum_congr rfl fun i _ => hq i β ν z k, ← Finset.smul_sum, Finset.sum_comm]
      simp only [map_sum, Finset.sum_smul]
  obtain ⟨sT, hsT, hsT'⟩ := hpart bT AT a vT hT hT0 hvT hvT0
  obtain ⟨sB, hsB, hsB'⟩ := hpart bX AX (fun i => (maps.base (u i) (t i)).val) vX hX hX0 hvX hvX0
  choose sZ hsZ hsZ' using fun c => hpart bZ (AZ c) (fun i => (maps.center c (u i) (t i)).val)
    (vZ c) (hZ c) (hZ0 c) (hvZ c) (hvZ0 c)
  let ε := Fintype.equivFin K
  refine (laurentFourierComparison_iff maps substitution allowed deg θ w vT vX vZ).mpr
    ⟨Fintype.card K, fun i => u (ε.symm i), fun i => t (ε.symm i), fun i => σ (ε.symm i),
    fun i => a (ε.symm i), fun i => sT (ε.symm i), fun i => sB (ε.symm i),
    fun c i => sZ c (ε.symm i), fun i => ⟨?_, ha _, hsT _, hsB _, fun c => hsZ c _⟩, ?_, ?_,
    fun c => ?_⟩
  · refine (fourierChamberScalarWeight_iff _ _ _ _ _).mpr ⟨fun l m h => ?_, fun l m z h => ?_⟩
    · by_contra hne
      obtain ⟨hl, ν, hν⟩ := hσ0 _ l m hne
      rcases h with h | ⟨j, hj, hj'⟩
      · exact h ((hallowed l).mpr hl)
      · exact absurd (hν ▸ hle ν j hj) (not_le.mpr hj')
    · obtain ⟨⟨β, hβ⟩, ν, hν⟩ := hσ0 _ l m fun h0 =>
        h ((congrArg (fun q : Polynomial ℂ => q.coeff z) h0).trans (Polynomial.coeff_zero z))
      obtain ⟨l0, k⟩ := l
      simp only at hβ
      subst hβ hν
      simp only at h
      rw [hσ] at h
      exact hg _ β ν z k (right_ne_zero_of_mul h)
  · exact hsT'.trans (Equiv.sum_comp ε.symm sT).symm
  · exact hsB'.trans (Equiv.sum_comp ε.symm sB).symm
  · exact (hsZ' c).trans (Equiv.sum_comp ε.symm (sZ c)).symm

end HodgeAtoms.BlowupCoefficientRings
