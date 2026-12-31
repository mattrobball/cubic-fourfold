module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.action.coefficient.basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.«def».iritani.z_poincare_pairing
public import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.ordinary_loop_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Finsupp.Antidiagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.section_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.enumeration_exponent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.enumeration_sign
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.koszul_word

/-!
The pairing of two sections of the blowup equals the pairing of two sections of the direct sum when
the pairings of all orders of their coefficient families agree.
-/

public section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct DirectSum
namespace HodgeAtoms.BlowupCoefficientRings

local notation "Idx[" d "]" => (({a // Even (d a)} →₀ ℕ) × Finset {a // Odd (d a)})
local notation "H[" Y "]" => OrdinaryCohomologyRing (ComplexPoint (SmoothProjectiveComplexVariety.over Y)) ℂ

/-- The exponents of bulk monomials: the parity of the weights, injectivity, the splitting of an
exponent, and the bound at odd variables. -/
theorem enumeration_exponent_facts {d : {a : ℕ // 0 < a} → ℕ} {J : Type} [LinearOrder J]
    (e : {a : ℕ // 0 < a} ≃ J) (θ : J → ℤ) (hθ : ∀ n, θ (e n) = 2 - (d n : ℤ))
    (E : Idx[d] → J →₀ ℕ) (hE : ∀ ν, E ν = ν.1.sum (fun n m => Finsupp.single (e n.val) m) +
      ∑ n ∈ ν.2, Finsupp.single (e n.val) 1) :
    (∀ n, Odd (θ (e n)) ↔ Odd (d n)) ∧ Function.Injective E ∧
      (∀ ν j, Odd (θ j) → E ν j ≤ 1) ∧
      ∀ m : J →₀ ℕ, (∀ j, Odd (θ j) → m j ≤ 1) → m ∈ Set.range E := by
  have hθodd : ∀ n, Odd (θ (e n)) ↔ Odd (d n) := fun n => by
    rw [hθ, Int.odd_sub]
    have h2 : ¬ Odd (2 : ℤ) := by decide
    simp [h2, Int.even_coe_nat]
  have hEinj : Function.Injective E := by
    have h := enumerationExponent_injective d e
    exact fun ν ν' h' => h (by simpa only [hE] using h')
  have hle : ∀ ν j, Odd (θ j) → E ν j ≤ 1 := by
    intro ν j hj
    obtain ⟨n, rfl⟩ := e.surjective j
    refine (mem_range_enumerationExponent_iff d e (E ν)).mp ⟨ν, (hE ν).symm⟩ n ((hθodd n).mp hj)
  refine ⟨hθodd, hEinj, hle, fun m hm => ?_⟩
  obtain ⟨ν, hν⟩ := (mem_range_enumerationExponent_iff (d := d) e m).2
    fun n hn => hm _ ((hθodd n).2 hn)
  exact ⟨ν, (hE ν).trans hν⟩

open scoped Classical in
/-- A homogeneous section of one summand has a coefficient family in the positive Fourier target. -/
theorem exists_targetFamily_of_sections
    {S M : Type} [CommRing S] [Algebra ℂ S] [AddCommMonoid M]
    {GS : ℤ → Submodule ℂ S} {degM : M →+ ℤ} {wtM : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wtM d) (coeffS : ℕ → ℤ → S →ₗ[ℂ] ℂ)
    {L J : Type} [LinearOrder J] (val : M → L) (hval : Function.Injective val)
    (e : {a : ℕ // 0 < a} ≃ J) (θ : J → ℤ) (hθ : ∀ n, θ (e n) = 2 - (d n : ℤ))
    (E : Idx[d] → J →₀ ℕ) (hE : ∀ ν, E ν = ν.1.sum (fun n m => Finsupp.single (e n.val) m) +
      ∑ n ∈ ν.2, Finsupp.single (e n.val) 1)
    (sgn : Idx[d] → ℤ) (wt : L → ℤ) (hwt : ∀ β, wt (val β) = degM β) (du : ℤ) (hdu : du < 0)
    (allowed : L × ℤ → Prop) (hallowed : ∀ β k, allowed (val β, k))
    (Y : SmoothProjectiveComplexVariety) {K : Type} [Fintype K] (b : K → H[Y])
    (deg : K → ℕ) (hb : ∀ i, ∃ α, b i = DirectSum.of _ (deg i) α) (w : ℤ)
    (f : K → coneBulkCompletedAlgebra data)
    (hf : ∀ i β ν z k, coeffS z k (coneBulkCoefficient data β ν (f i)) ≠ 0 →
      degM β + (E ν).sum (fun j m => (m : ℤ) * θ j) + 2 * (z : ℤ) + k * du = w - deg i) :
    ∃ v : fourierTargetPositivePiece (ComplexPoint Y.over) L J allowed
        (fun l => wt l.1 + l.2 * du) θ w,
      (∀ β ν z k, (v.val (val β, k) (E ν)).coeff z =
        sgn ν • ∑ i, coeffS z k (coneBulkCoefficient data β ν (f i)) • b i) ∧
      ∀ l m, v.val l m ≠ 0 → l.1 ∈ Set.range val ∧ m ∈ Set.range E := by
  obtain ⟨hθodd, hEinj, hle, _⟩ := enumeration_exponent_facts e θ hθ E hE
  exact exists_fourierTargetPositivePiece_of_array allowed wt du hdu θ w val hval hallowed E hEinj
    hle b deg hb sgn (fun i β ν z k => coeffS z k (coneBulkCoefficient data β ν (f i)))
    fun i β ν z k hne => by
      have h := hf i β ν z k hne
      rw [hwt]
      linarith

open scoped Classical in
/-- Let `f`, `u` and `g`, `u'` be sections of the blowup and of the direct sum. If the pairings of
all orders of their coefficient families agree, then the graded pairing of `f` and `g` equals that
of `u` and `u'`. -/
theorem pairing_eq_of_related_families
    {S M : Type} [CommRing S] [Algebra ℂ S] [AddCommMonoid M] [Finset.HasAntidiagonal M]
    {GS : ℤ → Submodule ℂ S} {degM : M →+ ℤ} {wtM : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wtM d)
    (coeffS : ℕ → ℤ → S →ₗ[ℂ] ℂ)
    (hS : ∀ (x y : S) (z : ℕ) (k : ℤ),
      (Function.support fun a : ℤ => ∑ q ∈ Finset.antidiagonal z,
        coeffS q.1 a x * coeffS q.2 (k - a) y).Finite ∧
      coeffS z k (x * y) = ∑ᶠ a : ℤ, ∑ q ∈ Finset.antidiagonal z,
        coeffS q.1 a x * coeffS q.2 (k - a) y)
    (hext : ∀ x y : coneBulkCompletedAlgebra data, (∀ β ν z k,
      coeffS z k (coneBulkCoefficient data β ν x) = coeffS z k (coneBulkCoefficient data β ν y)) →
        x = y)
    {L J : Type} [Add L] [LinearOrder J] (val : M → L) (hval : Function.Injective val)
    (hvadd : ∀ x y : M, val (x + y) = val x + val y)
    (e : {a : ℕ // 0 < a} ≃ J) (θ : J → ℤ) (hθ : ∀ n, θ (e n) = 2 - (d n : ℤ))
    (E : Idx[d] → J →₀ ℕ) (hE : ∀ ν, E ν = ν.1.sum (fun n m => Finsupp.single (e n.val) m) +
      ∑ n ∈ ν.2, Finsupp.single (e n.val) 1)
    (sgn : Idx[d] → ℤ) (hsgn : ∀ ν, sgn ν =
      bulkKoszulSign θ ((ν.2.sort (· ≤ ·)).map (fun n => e n.val)).get)
    (wt : L → ℤ) (hwt : ∀ β, wt (val β) = degM β) (du : ℤ)
    (zNeg parity : coneBulkCompletedAlgebra data →ₗ[ℂ] coneBulkCompletedAlgebra data)
    (hz : ∀ β ν z k x, coeffS z k (coneBulkCoefficient data β ν (zNeg x)) =
      (-1 : ℂ) ^ z * coeffS z k (coneBulkCoefficient data β ν x))
    (hp : ∀ (β : M) (ν : Idx[d]) z k x, coeffS z k (coneBulkCoefficient data β ν (parity x)) =
      (-1 : ℂ) ^ ν.2.card * coeffS z k (coneBulkCoefficient data β ν x))
    (Xt X C : SmoothProjectiveComplexVariety) (ρ : ℤ)
    {IX IZ A : Type} [Fintype IX] [Fintype IZ] [Fintype A]
    (bT : IX ⊕ (A × IZ) → H[Xt]) (degT : IX ⊕ (A × IZ) → ℕ)
    (hbT : ∀ i, ∃ α, bT i = DirectSum.of _ (degT i) α)
    (bX : IX → H[X]) (degX : IX → ℕ) (hbX : ∀ i, ∃ α, bX i = DirectSum.of _ (degX i) α)
    (bZ : IZ → H[C]) (degZ : IZ → ℕ) (hbZ : ∀ i, ∃ α, bZ i = DirectSum.of _ (degZ i) α)
    (Hom : ℤ → coneBulkCompletedAlgebra data → Prop)
    (hHom : ∀ w x, Hom w x → ∀ β ν z k, coeffS z k (coneBulkCoefficient data β ν x) ≠ 0 →
      degM β + (E ν).sum (fun j m => (m : ℤ) * θ j) + 2 * (z : ℤ) + k * du = w)
    (ks : ℤ → L × ℤ → (J →₀ ℕ) → (J →₀ ℕ) → ℂ)
    (hks : ∀ w l m₁ m₂, ks w l m₁ m₂ =
      ((bulkKoszulSign θ (m₁.toMultiset.sort (· ≤ ·) ++ m₂.toMultiset.sort (· ≤ ·)).get : ℤ) : ℂ) *
        (-1 : ℂ) ^ (m₂.sum (fun j m => (m : ℤ) * θ j) *
          (w - (wt l.1 + l.2 * du) - m₁.sum (fun j m => (m : ℤ) * θ j))))
    (term : ∀ Y : SmoothProjectiveComplexVariety, (L × ℤ → (J →₀ ℕ) → Polynomial H[Y]) →
      (L × ℤ → (J →₀ ℕ) → Polynomial H[Y]) → ℤ → L → (J →₀ ℕ) → ℤ →
      (L × ℤ) × (L × ℤ) × (J →₀ ℕ) × (J →₀ ℕ) → Polynomial ℂ)
    (hterm : ∀ Y f g w l m k x, (∀ j, Odd (θ j) → m j ≤ 1) → x.1.1 + x.2.1.1 = l →
      x.1.2 + x.2.1.2 = k → x.2.2.1 + x.2.2.2 = m → term Y f g w l m k x =
        ks w x.1 x.2.2.1 x.2.2.2 • zPoincarePairing Y (f x.1 x.2.2.1) (g x.2.1 x.2.2.2))
    (hterm0 : ∀ Y f g w l m k x, ¬ (x.1.1 + x.2.1.1 = l ∧ x.1.2 + x.2.1.2 = k ∧
      x.2.2.1 + x.2.2.2 = m) → term Y f g w l m k x = 0)
    (w : ℤ) (f u g u' : IX ⊕ (A × IZ) → coneBulkCompletedAlgebra data)
    (hf : ∀ i, Hom (w - degT i) (f i)) (huX : ∀ i, Hom (w - degX i) (u (.inl i)))
    (huZ : ∀ a i, Hom (w - ρ - degZ i) (u (.inr (a, i))))
    (F G : L × ℤ → (J →₀ ℕ) → Polynomial H[Xt]) (FX GX : L × ℤ → (J →₀ ℕ) → Polynomial H[X])
    (FZ GZ : A → L × ℤ → (J →₀ ℕ) → Polynomial H[C])
    (hF : ∀ β ν z k, (F (val β, k) (E ν)).coeff z =
      sgn ν • ∑ i, coeffS z k (coneBulkCoefficient data β ν (f i)) • bT i)
    (hG : ∀ β ν z k, (G (val β, k) (E ν)).coeff z =
      sgn ν • ∑ i, coeffS z k (coneBulkCoefficient data β ν (g i)) • bT i)
    (hFX : ∀ β ν z k, (FX (val β, k) (E ν)).coeff z =
      sgn ν • ∑ i, coeffS z k (coneBulkCoefficient data β ν (u (.inl i))) • bX i)
    (hGX : ∀ β ν z k, (GX (val β, k) (E ν)).coeff z =
      sgn ν • ∑ i, coeffS z k (coneBulkCoefficient data β ν (u' (.inl i))) • bX i)
    (hFZ : ∀ a β ν z k, (FZ a (val β, k) (E ν)).coeff z =
      sgn ν • ∑ i, coeffS z k (coneBulkCoefficient data β ν (u (.inr (a, i)))) • bZ i)
    (hGZ : ∀ a β ν z k, (GZ a (val β, k) (E ν)).coeff z =
      sgn ν • ∑ i, coeffS z k (coneBulkCoefficient data β ν (u' (.inr (a, i)))) • bZ i)
    (hF0 : ∀ l m, F l m ≠ 0 → l.1 ∈ Set.range val ∧ m ∈ Set.range E)
    (hG0 : ∀ l m, G l m ≠ 0 → l.1 ∈ Set.range val ∧ m ∈ Set.range E)
    (hFX0 : ∀ l m, FX l m ≠ 0 → l.1 ∈ Set.range val ∧ m ∈ Set.range E)
    (hGX0 : ∀ l m, GX l m ≠ 0 → l.1 ∈ Set.range val ∧ m ∈ Set.range E)
    (hFZ0 : ∀ a l m, FZ a l m ≠ 0 → l.1 ∈ Set.range val ∧ m ∈ Set.range E)
    (hGZ0 : ∀ a l m, GZ a l m ≠ 0 → l.1 ∈ Set.range val ∧ m ∈ Set.range E)
    (hpair : ∀ l m k,
      (Function.support (term Xt F G w l m k)).Finite ∧
      (Function.support (term X FX GX w l m k)).Finite ∧
      (∀ a, (Function.support (term C (FZ a) (GZ a) (w - ρ) l m k)).Finite) ∧
      ∑ᶠ x, term Xt F G w l m k x =
        ∑ᶠ x, term X FX GX w l m k x + ∑ a, ∑ᶠ x, term C (FZ a) (GZ a) (w - ρ) l m k x) :
    gradedPairingExtension (A := coneBulkCompletedAlgebra data) (ordinaryPoincarePairing Xt)
        zNeg parity (∑ i, bT i ⊗ₜ[ℂ] f i) (∑ i, bT i ⊗ₜ[ℂ] g i) =
      gradedPairingExtension (A := coneBulkCompletedAlgebra data) (ordinaryPoincarePairing X)
          zNeg parity (∑ i, bX i ⊗ₜ[ℂ] u (.inl i)) (∑ i, bX i ⊗ₜ[ℂ] u' (.inl i)) +
        ∑ a, gradedPairingExtension (A := coneBulkCompletedAlgebra data) (ordinaryPoincarePairing C)
          zNeg parity (∑ i, bZ i ⊗ₜ[ℂ] u (.inr (a, i))) (∑ i, bZ i ⊗ₜ[ℂ] u' (.inr (a, i))) := by
  obtain ⟨hθodd, hEinj, hle, _⟩ := enumeration_exponent_facts e θ hθ E hE
  have hEsplit : ∀ ν ν₁ ν₂ : Idx[d], E ν₁ + E ν₂ = E ν ↔
      ν₁.1 + ν₂.1 = ν.1 ∧ ν₁.2 ⊆ ν.2 ∧ ν₂.2 = ν.2 \ ν₁.2 := fun ν ν₁ ν₂ => by
    simp only [hE]
    exact enumerationExponent_add_eq_iff d e ν ν₁ ν₂
  -- The pairing of two sections of one summand, read on coefficients.
  have hsec : ∀ (Y : SmoothProjectiveComplexVariety) {K : Type} [Fintype K] (b : K → H[Y])
      (deg : K → ℕ), (∀ i, ∃ α, b i = DirectSum.of _ (deg i) α) →
      ∀ (w : ℤ) (f g : K → coneBulkCompletedAlgebra data), (∀ i, Hom (w - deg i) (f i)) →
      ∀ (F G : L × ℤ → (J →₀ ℕ) → Polynomial H[Y]),
      (∀ β ν z k, (F (val β, k) (E ν)).coeff z =
        sgn ν • ∑ i, coeffS z k (coneBulkCoefficient data β ν (f i)) • b i) →
      (∀ β ν z k, (G (val β, k) (E ν)).coeff z =
        sgn ν • ∑ i, coeffS z k (coneBulkCoefficient data β ν (g i)) • b i) →
      (∀ l m, F l m ≠ 0 → l.1 ∈ Set.range val ∧ m ∈ Set.range E) →
      (∀ l m, G l m ≠ 0 → l.1 ∈ Set.range val ∧ m ∈ Set.range E) →
      ∀ β ν z k, (Function.support (term Y F G w (val β) (E ν) k)).Finite →
        (sgn ν : ℂ) * coeffS z k (coneBulkCoefficient data β ν
          (gradedPairingExtension (A := coneBulkCompletedAlgebra data) (ordinaryPoincarePairing Y)
            zNeg parity (∑ i, b i ⊗ₜ[ℂ] f i) (∑ j, b j ⊗ₜ[ℂ] g j))) =
          (∑ᶠ x, term Y F G w (val β) (E ν) k x).coeff z := by
    intro Y K _ b deg hb w f g hf F G hF hG hF0 hG0 β ν z k hfin
    refine sectionPairing_coefficient data coeffS hS Y b deg hb val hval hvadd E hEinj hEsplit sgn
      (ks w) f g zNeg parity hz hp F G hF hG hF0 hG0 ?_ β ν z k (term Y F G w (val β) (E ν) k)
      (fun x h1 h2 h3 => hterm Y F G w _ _ k x (hle ν) h1 h2 h3)
      (fun x h => hterm0 Y F G w _ _ k x h) hfin
    intro i β' ν' ν₁ ν₂ a z' hsum hne
    have hdeg := hHom _ _ (hf i) β' ν₁ z' a hne
    simp only [hks, hsgn]
    rw [hE, hE, hE] at hsum
    have h1 := pairingSign_mul_enumerationSign d e θ hθodd ν' ν₁ ν₂ hsum
      (w - (wt (val β') + a * du) - (E ν₁).sum (fun j m => (m : ℤ) * θ j)) z' (deg i)
      (by rw [hwt]; linarith)
    rw [← hE ν₁, ← hE ν₂] at h1
    exact h1
  have hsgn0 : ∀ ν, (sgn ν : ℂ) ≠ 0 := fun ν h => by
    have h1 := QRR.bulkKoszulSign_mul_self θ ((ν.2.sort (· ≤ ·)).map (fun n => e n.val)).get
    rw [← hsgn, Int.cast_eq_zero.mp h, mul_zero] at h1
    exact zero_ne_one h1
  refine hext _ _ fun β ν z k => mul_left_cancel₀ (hsgn0 ν) ?_
  obtain ⟨h1, h2, h3, h4⟩ := hpair (val β) (E ν) k
  have h5 := congrArg (fun q : Polynomial ℂ => q.coeff z) h4
  simp only [Polynomial.coeff_add, Polynomial.finsetSum_coeff] at h5
  refine (hsec Xt bT degT hbT w f g hf F G hF hG hF0 hG0 β ν z k h1).trans ?_
  rw [h5]
  have hadd : ∀ (q : coneBulkCompletedAlgebra data) (q' : A → coneBulkCompletedAlgebra data),
      (sgn ν : ℂ) * coeffS z k (coneBulkCoefficient data β ν (q + ∑ a, q' a)) =
        (sgn ν : ℂ) * coeffS z k (coneBulkCoefficient data β ν q) +
          ∑ a, (sgn ν : ℂ) * coeffS z k (coneBulkCoefficient data β ν (q' a)) := by
    intro q q'
    simp only [map_add, map_sum, mul_add, Finset.mul_sum]
  refine Eq.trans ?_ (hadd _ _).symm
  rw [hsec X bX degX hbX w (fun i => u (.inl i)) (fun i => u' (.inl i)) huX FX GX
    hFX hGX hFX0 hGX0 β ν z k h2]
  refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
  exact (hsec C bZ degZ hbZ (w - ρ) (fun i => u (.inr (a, i))) (fun i => u' (.inr (a, i)))
    (huZ a) (FZ a) (GZ a) (hFZ a) (hGZ a) (hFZ0 a) (hGZ0 a) β ν z k (h3 a)).symm

end HodgeAtoms.BlowupCoefficientRings
