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
public import HodgeAtoms.Nodes.«def».iritani.laurent_fourier_comparison
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.RingTheory.GradedAlgebra.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.isometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.matrix_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.chamber_columns
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.enumeration_exponent
import HodgeAtoms.Nodes.Concepts.PiGradedDecomposition

/-!
The comparison of Fourier coefficients and the isometry property for the matrix `Φ A⁻¹` of the
completed Fourier projections.
-/

public section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct DirectSum
namespace HodgeAtoms.BlowupCoefficientRings

local notation "Idx[" d "]" => (({a // Even (d a)} →₀ ℕ) × Finset {a // Odd (d a)})
local notation "H[" Y "]" => OrdinaryCohomologyRing (ComplexPoint (SmoothProjectiveComplexVariety.over Y)) ℂ

/-- Suppose that the columns of the matrices `A` and `Φ` are the coefficients of the blowup
projection, after the substitution of the exceptional variable, and of the projections to the base
and to the center, of completed points of the source, and that `A` is invertible and its inverse
preserves degrees. Then the coefficient families of a homogeneous section `f` and of `Φ A⁻¹ f` are
related by the comparison of Fourier coefficients. -/
theorem comparison_of_projections
    {S M : Type} [CommRing S] [Algebra ℂ S] [AddCommMonoid M]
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
    (energy : M →+ ℕ) (hfin : ∀ b : ℕ, {β : M | energy β < b}.Finite)
    {L J : Type} [AddCommGroup L] [LinearOrder J] (val : M → L) (hval : Function.Injective val)
    (hvadd : ∀ x y : M, val (x + y) = val x + val y)
    (e : {a : ℕ // 0 < a} ≃ J) (θ : J → ℤ) (hθ : ∀ n, θ (e n) = 2 - (d n : ℤ))
    (E : Idx[d] → J →₀ ℕ) (hE : ∀ ν, E ν = ν.1.sum (fun n m => Finsupp.single (e n.val) m) +
      ∑ n ∈ ν.2, Finsupp.single (e n.val) 1)
    (sgn : Idx[d] → ℤ) (hsgn : ∀ ν, sgn ν =
      bulkKoszulSign θ ((ν.2.sort (· ≤ ·)).map (fun n => e n.val)).get)
    (wt : L → ℤ) (hwt : ∀ β, wt (val β) = degM β) (du : ℤ) (hdu : du < 0)
    (allowed : L × ℤ → Prop) (hallowed : ∀ l, allowed l ↔ l.1 ∈ Set.range val)
    (Ct : Set L) (sub : L → L × ℤ) (hsub : Function.Injective sub)
    (hsubC : ∀ x ∈ Ct, (sub x).1 ∈ Set.range val) (chamberDegree : L × ℤ → ℤ)
    (Xt X C : SmoothProjectiveComplexVariety) {V : Type} [AddCommGroup V] [Module ℂ V]
    {G : Σ' (carrier : ℤ → Submodule ℂ V) (levels : ∀ w, ℕ → Submodule ℂ (carrier w)),
      ∀ w, Antitone (levels w)} {r : ℕ}
    (maps : FourierProjectionMaps G
      (fourierTargetPositivePiece (ComplexPoint Xt.over) L J (fun l => l.1 ∈ Ct ∧ l.2 = 0)
        chamberDegree θ)
      (fourierTargetPositivePiece (ComplexPoint X.over) L J allowed
        (fun l => wt l.1 + l.2 * du) θ)
      (fourierTargetPositivePiece (ComplexPoint C.over) L J allowed
        (fun l => wt l.1 + l.2 * du) θ) r)
    (grading : ℤ × ZMod 2 → Submodule ℤ (coneBulkCompletedAlgebra data))
    (hgr : ∀ w x, x ∈ grading w → ∀ β (ν : Idx[d]) z k,
      coeffS z k (coneBulkCoefficient data β ν x) ≠ 0 →
        degM β + (ν.1.sum (fun n m => (m : ℤ) * (2 - (d n.val : ℤ))) +
          ∑ n ∈ ν.2, (2 - (d n.val : ℤ))) + 2 * (z : ℤ) + k * du = w.1)
    {IX IZ : Type} [Fintype IX] [Fintype IZ]
    (bT : IX ⊕ (Fin (r - 1) × IZ) → H[Xt]) (degT : IX ⊕ (Fin (r - 1) × IZ) → ℕ)
    (bX : IX → H[X]) (bZ : IZ → H[C])
    (par : IX ⊕ (Fin (r - 1) × IZ) → ZMod 2)
    (t : ∀ i : IX ⊕ (Fin (r - 1) × IZ), (TauCeti.ModuleTower.quotients (R := ℂ)
      (M := G.1 (degT i : ℤ)) (G.2.1 (degT i : ℤ)) (G.2.2 (degT i : ℤ))).lim)
    (A Φ : Module.End (coneBulkCompletedAlgebra data)
      (IX ⊕ (Fin (r - 1) × IZ) → coneBulkCompletedAlgebra data)) (hA : IsUnit A)
    (hAinv : ∀ w p f, (∀ i, f i ∈ grading (w - (degT i : ℤ), p - par i)) →
      ∀ i, Ring.inverse A f i ∈ grading (w - (degT i : ℤ), p - par i))
    (hT : ∀ i, ∀ a : L × ℤ → (J →₀ ℕ) → Polynomial H[Xt],
      FourierCoefficientReindex (fun l : L × ℤ => sub l.1) (maps.blowup (degT i : ℤ) (t i)).val a →
      ∀ β ν z k, (a (val β, k) (E ν)).coeff z =
        sgn ν • ∑ j, coeffS z k (coneBulkCoefficient data β ν
          (A (Pi.basisFun (coneBulkCompletedAlgebra data) _ i) j)) • bT j)
    (hX : ∀ i β ν z k, ((maps.base (degT i : ℤ) (t i)).val (val β, k) (E ν)).coeff z =
      sgn ν • ∑ j, coeffS z k (coneBulkCoefficient data β ν
        (Φ (Pi.basisFun (coneBulkCompletedAlgebra data) _ i) (.inl j))) • bX j)
    (hZ : ∀ i c β ν z k, ((maps.center c (degT i : ℤ) (t i)).val (val β, k) (E ν)).coeff z =
      sgn ν • ∑ j, coeffS z k (coneBulkCoefficient data β ν
        (Φ (Pi.basisFun (coneBulkCompletedAlgebra data) _ i) (.inr (c, j)))) • bZ j)
    (w : ℤ) (f : IX ⊕ (Fin (r - 1) × IZ) → coneBulkCompletedAlgebra data)
    (hf : ∀ i, ∃ p, f i ∈ grading (w - (degT i : ℤ), p))
    (vT : fourierTargetPositivePiece (ComplexPoint Xt.over) L J allowed
      (fun l => wt l.1 + l.2 * du) θ w)
    (vX : fourierTargetPositivePiece (ComplexPoint X.over) L J allowed
      (fun l => wt l.1 + l.2 * du) θ w)
    (vZ : Fin (r - 1) → fourierTargetPositivePiece (ComplexPoint C.over) L J allowed
      (fun l => wt l.1 + l.2 * du) θ (w - r))
    (hvT : ∀ β ν z k, (vT.val (val β, k) (E ν)).coeff z =
      sgn ν • ∑ i, coeffS z k (coneBulkCoefficient data β ν (f i)) • bT i)
    (hvX : ∀ β ν z k, (vX.val (val β, k) (E ν)).coeff z =
      sgn ν • ∑ i, coeffS z k (coneBulkCoefficient data β ν
        ((Φ * Ring.inverse A) f (.inl i))) • bX i)
    (hvZ : ∀ c β ν z k, ((vZ c).val (val β, k) (E ν)).coeff z =
      sgn ν • ∑ i, coeffS z k (coneBulkCoefficient data β ν
        ((Φ * Ring.inverse A) f (.inr (c, i)))) • bZ i) :
    LaurentFourierComparison maps (fun l => sub l.1) {l | allowed l}
      (fun l => wt l.1 + l.2 * du) θ w vT.val vX.val fun c => (vZ c).val := by
  classical
  obtain ⟨hAnti⟩ := nonempty_hasAntidiagonal_of_energy energy hfin
  have hθodd : ∀ n, Odd (θ (e n)) ↔ Odd (d n) := by
    intro n
    rw [hθ n, Int.odd_sub]
    simp only [Int.odd_iff, Int.even_iff, Nat.odd_iff]
    omega
  have hrange : ∀ m : J →₀ ℕ, (∀ j, Odd (θ j) → m j ≤ 1) → m ∈ Set.range E := by
    intro m hm
    obtain ⟨ν, hν⟩ := (mem_range_enumerationExponent_iff (d := d) e m).2
      fun n hn => hm _ ((hθodd n).2 hn)
    exact ⟨ν, (hE ν).trans hν⟩
  have hsupp : ∀ (Y : SmoothProjectiveComplexVariety) (u : ℤ)
      (v : fourierTargetPositivePiece (ComplexPoint Y.over) L J allowed
        (fun l => wt l.1 + l.2 * du) θ u) l m, v.val l m ≠ 0 →
      l.1 ∈ Set.range val ∧ m ∈ Set.range E := by
    intro Y u v l m hne
    have h1 := support_of_mem_fourierTargetPositivePiece v.property l m hne
    exact ⟨(hallowed l).1 h1.1, hrange m h1.2⟩
  have hbulk : ∀ ν : Idx[d], (E ν).sum (fun j m => (m : ℤ) * θ j) =
      ν.1.sum (fun n m => (m : ℤ) * (2 - (d n.val : ℤ))) + ∑ n ∈ ν.2, (2 - (d n.val : ℤ)) := by
    intro ν
    have h1 := enumerationExponent_sum (d := d) e θ ν
    simp only [nsmul_eq_mul, hθ] at h1
    rw [hE]
    exact h1
  have hcol : ∀ i, ∃ a : L × ℤ → (J →₀ ℕ) → Polynomial H[Xt],
      FourierCoefficientReindex (fun l : L × ℤ => sub l.1)
        (maps.blowup (degT i : ℤ) (t i)).val a ∧
      ∀ l m, a l m ≠ 0 → l.1 ∈ Set.range val ∧ m ∈ Set.range E := by
    intro i
    obtain ⟨a, h1, h2⟩ := exists_reindex_of_chamber Ct sub hsub
      (maps.blowup (degT i : ℤ) (t i)).val
      (fun l m hne => (support_of_mem_fourierTargetPositivePiece
        (maps.blowup (degT i : ℤ) (t i)).property l m hne).1)
    refine ⟨a, h1, fun l m hne => ?_⟩
    obtain ⟨x, hx, hxl, hne'⟩ := h2 l m hne
    exact ⟨hxl ▸ hsubC x hx, hrange m (support_of_mem_fourierTargetPositivePiece
      (maps.blowup (degT i : ℤ) (t i)).property _ m hne').2⟩
  choose a ha ha0 using hcol
  have hg : ∀ i β (ν : Idx[d]) z k,
      coeffS z k (coneBulkCoefficient data β ν (Ring.inverse A f i)) ≠ 0 →
      degM β + (ν.1.sum (fun n m => (m : ℤ) * (2 - (d n.val : ℤ))) +
        ∑ n ∈ ν.2, (2 - (d n.val : ℤ))) + 2 * (z : ℤ) + k * du = w - (degT i : ℤ) := by
    choose q hq using hf
    let fq : ZMod 2 → IX ⊕ (Fin (r - 1) × IZ) → coneBulkCompletedAlgebra data :=
      fun v i => if q i + par i = v then f i else 0
    have hfq : ∀ v i, fq v i ∈ grading (w - (degT i : ℤ), v - par i) := by
      intro v i
      by_cases h : q i + par i = v
      · have h1 : v - par i = q i := by rw [← h, add_sub_cancel_right]
        simp only [fq, h, if_true, h1]
        exact hq i
      · simp only [fq, h, if_false]
        exact Submodule.zero_mem _
    have hsum : f = ∑ v, fq v := by
      funext i
      rw [Finset.sum_apply]
      simp [fq]
    intro i β ν z k hne
    rw [hsum, map_sum, Finset.sum_apply, map_sum, map_sum] at hne
    obtain ⟨v, _, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact hgr _ _ (hAinv w v (fq v) (hfq v) i) β ν z k hv
  exact laurentFourierComparison_of_matrices data coeffS hS hbd hfinz val hval hvadd e θ hθodd
    E hE sgn hsgn (fun l => wt l.1 + l.2 * du) {l | allowed l} hallowed maps
    (fun l => sub l.1) bT bX bZ (fun i => (degT i : ℤ)) t a ha A Φ hA
    (fun i => hT i (a i) (ha i)) hX (fun c i => hZ i c) ha0
    (fun i => hsupp X _ (maps.base (degT i : ℤ) (t i)))
    (fun c i => hsupp C _ (maps.center c (degT i : ℤ) (t i))) w f
    (fun i β ν z k hne => by
      have h1 := hg i β ν z k hne
      rw [hbulk, hwt]
      linarith)
    vT.val vX.val (fun c => (vZ c).val) hvT hvX hvZ (hsupp Xt _ vT) (hsupp X _ vX)
    fun c => hsupp C _ (vZ c)

open scoped Classical in
/-- Let `Ψ` be a matrix over the completed ring that preserves degrees, up to the shift `r` on the
center, and suppose that the coefficient families of a homogeneous section and of its image are
related by `Comp`. If the pairings of all orders of related coefficient families agree, then `Ψ`
respects the graded pairings. -/
theorem isometry_of_comparison
    {S M : Type} [CommRing S] [Algebra ℂ S] [AddCommMonoid M]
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
    (energy : M →+ ℕ) (hfin : ∀ b : ℕ, {β : M | energy β < b}.Finite)
    {L J : Type} [AddCommGroup L] [LinearOrder J] (val : M → L) (hval : Function.Injective val)
    (hvadd : ∀ x y : M, val (x + y) = val x + val y)
    (e : {a : ℕ // 0 < a} ≃ J) (θ : J → ℤ) (hθ : ∀ n, θ (e n) = 2 - (d n : ℤ))
    (E : Idx[d] → J →₀ ℕ) (hE : ∀ ν, E ν = ν.1.sum (fun n m => Finsupp.single (e n.val) m) +
      ∑ n ∈ ν.2, Finsupp.single (e n.val) 1)
    (sgn : Idx[d] → ℤ) (hsgn : ∀ ν, sgn ν =
      bulkKoszulSign θ ((ν.2.sort (· ≤ ·)).map (fun n => e n.val)).get)
    (wt : L → ℤ) (hwt : ∀ β, wt (val β) = degM β) (du : ℤ) (hdu : du < 0)
    (allowed : L × ℤ → Prop) (hallowed : ∀ l, allowed l ↔ l.1 ∈ Set.range val)
    (Xt X C : SmoothProjectiveComplexVariety) {r : ℕ}
    (grading : ℤ × ZMod 2 → Submodule ℤ (coneBulkCompletedAlgebra data))
    (hgr : ∀ w x, x ∈ grading w → ∀ β (ν : Idx[d]) z k,
      coeffS z k (coneBulkCoefficient data β ν x) ≠ 0 →
        degM β + (ν.1.sum (fun n m => (m : ℤ) * (2 - (d n.val : ℤ))) +
          ∑ n ∈ ν.2, (2 - (d n.val : ℤ))) + 2 * (z : ℤ) + k * du = w.1)
    {IX IZ : Type} [Fintype IX] [Fintype IZ]
    (bT : IX ⊕ (Fin (r - 1) × IZ) → H[Xt]) (degT : IX ⊕ (Fin (r - 1) × IZ) → ℕ)
    (bX : IX → H[X]) (degX : IX → ℕ) (bZ : IZ → H[C]) (degZ : IZ → ℕ)
    (par : IX ⊕ (Fin (r - 1) × IZ) → ZMod 2)
    (Ψ : Module.End (coneBulkCompletedAlgebra data)
      (IX ⊕ (Fin (r - 1) × IZ) → coneBulkCompletedAlgebra data))
    (Comp : ℤ → (L × ℤ → (J →₀ ℕ) → Polynomial H[Xt]) → (L × ℤ → (J →₀ ℕ) → Polynomial H[X]) →
      (Fin (r - 1) → L × ℤ → (J →₀ ℕ) → Polynomial H[C]) → Prop)
    (hcomp : ∀ (w : ℤ) (f : IX ⊕ (Fin (r - 1) × IZ) → coneBulkCompletedAlgebra data),
      (∀ i, ∃ p, f i ∈ grading (w - (degT i : ℤ), p)) →
      ∀ (vT : fourierTargetPositivePiece (ComplexPoint Xt.over) L J allowed
          (fun l => wt l.1 + l.2 * du) θ w)
        (vX : fourierTargetPositivePiece (ComplexPoint X.over) L J allowed
          (fun l => wt l.1 + l.2 * du) θ w)
        (vZ : Fin (r - 1) → fourierTargetPositivePiece (ComplexPoint C.over) L J allowed
          (fun l => wt l.1 + l.2 * du) θ (w - r)),
        (∀ β ν z k, (vT.val (val β, k) (E ν)).coeff z =
          sgn ν • ∑ i, coeffS z k (coneBulkCoefficient data β ν (f i)) • bT i) →
        (∀ β ν z k, (vX.val (val β, k) (E ν)).coeff z =
          sgn ν • ∑ i, coeffS z k (coneBulkCoefficient data β ν (Ψ f (.inl i))) • bX i) →
        (∀ c β ν z k, ((vZ c).val (val β, k) (E ν)).coeff z =
          sgn ν • ∑ i, coeffS z k (coneBulkCoefficient data β ν (Ψ f (.inr (c, i)))) • bZ i) →
        Comp w vT.val vX.val fun c => (vZ c).val)
    (zNeg parity : coneBulkCompletedAlgebra data →ₗ[ℂ] coneBulkCompletedAlgebra data)
    (hz : ∀ β ν z k x, coeffS z k (coneBulkCoefficient data β ν (zNeg x)) =
      (-1 : ℂ) ^ z * coeffS z k (coneBulkCoefficient data β ν x))
    (hp : ∀ (β : M) (ν : Idx[d]) z k x, coeffS z k (coneBulkCoefficient data β ν (parity x)) =
      (-1 : ℂ) ^ ν.2.card * coeffS z k (coneBulkCoefficient data β ν x))
    [GradedRing grading]
    (hbT : ∀ i, ∃ α, bT i = DirectSum.of _ (degT i) α)
    (hbX : ∀ i, ∃ α, bX i = DirectSum.of _ (degX i) α)
    (hbZ : ∀ i, ∃ α, bZ i = DirectSum.of _ (degZ i) α)
    (hΨX : ∀ w p f, (∀ i, f i ∈ grading (w - (degT i : ℤ), p - par i)) →
      ∀ i, Ψ f (.inl i) ∈ grading (w - (degX i : ℤ), p - par (.inl i)))
    (hΨZ : ∀ w p f, (∀ i, f i ∈ grading (w - (degT i : ℤ), p - par i)) →
      ∀ c i, Ψ f (.inr (c, i)) ∈
        grading (w - (r : ℤ) - (degZ i : ℤ), p - par (.inr (c, i))))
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
    (hpair : ∀ w w' f f' u u' h h', Comp w f u h →
      Comp w' f' u' h' → ∀ l m k,
      (Function.support (term Xt f f' w l m k)).Finite ∧
      (Function.support (term X u u' w l m k)).Finite ∧
      (∀ a, (Function.support (term C (h a) (h' a) (w - (r : ℤ)) l m k)).Finite) ∧
      ∑ᶠ x, term Xt f f' w l m k x =
        ∑ᶠ x, term X u u' w l m k x + ∑ a, ∑ᶠ x, term C (h a) (h' a) (w - (r : ℤ)) l m k x)
    (f g : IX ⊕ (Fin (r - 1) × IZ) → coneBulkCompletedAlgebra data) :
    gradedPairingExtension (A := coneBulkCompletedAlgebra data) (ordinaryPoincarePairing Xt)
        zNeg parity (∑ i, bT i ⊗ₜ[ℂ] f i) (∑ i, bT i ⊗ₜ[ℂ] g i) =
      gradedPairingExtension (A := coneBulkCompletedAlgebra data) (ordinaryPoincarePairing X)
          zNeg parity (∑ i, bX i ⊗ₜ[ℂ] Ψ f (.inl i)) (∑ i, bX i ⊗ₜ[ℂ] Ψ g (.inl i)) +
        ∑ a, gradedPairingExtension (A := coneBulkCompletedAlgebra data) (ordinaryPoincarePairing C)
          zNeg parity (∑ i, bZ i ⊗ₜ[ℂ] Ψ f (.inr (a, i))) (∑ i, bZ i ⊗ₜ[ℂ] Ψ g (.inr (a, i))) := by
  classical
  obtain ⟨hAnti⟩ := nonempty_hasAntidiagonal_of_energy energy hfin
  have hbulk : ∀ ν : Idx[d], (E ν).sum (fun j m => (m : ℤ) * θ j) =
      ν.1.sum (fun n m => (m : ℤ) * (2 - (d n.val : ℤ))) + ∑ n ∈ ν.2, (2 - (d n.val : ℤ)) := by
    intro ν
    have h1 := enumerationExponent_sum (d := d) e θ ν
    simp only [nsmul_eq_mul, hθ] at h1
    rw [hE]
    exact h1
  refine pairing_eq_of_comparison data coeffS hS hext val hval hvadd e θ hθ E hE sgn hsgn wt hwt
    du hdu allowed (fun β k => (hallowed _).2 ⟨β, rfl⟩) zNeg parity hz hp Xt X C (r : ℤ)
    bT degT hbT bX degX hbX bZ degZ hbZ (fun w x => ∃ p, x ∈ grading (w, p))
    (fun w x hx β ν z k hne => ?_) Ψ.toAddMonoidHom (fun f => ?_)
    Comp (fun w f hf hfX hfZ vT vX vZ hvT hvX hvZ => ?_)
    ks hks term hterm hterm0 hpair f g
  · obtain ⟨p, hp⟩ := hx
    have h1 := hgr _ _ hp β ν z k hne
    rw [hbulk]
    linarith
  · letI hD : DirectSum.Decomposition (fun v : ℤ × ZMod 2 =>
        AddSubgroup.pi Set.univ (fun i : IX ⊕ (Fin (r - 1) × IZ) =>
          (grading (v - ((degT i : ℤ), par i))).toAddSubgroup)) :=
      HodgeAtoms.Nodes.Concepts.PiGradedDecomposition.piGradedDecomposition grading
        (fun i => ((degT i : ℤ), par i))
    rw [← DirectSum.sum_support_decompose (fun v : ℤ × ZMod 2 =>
        AddSubgroup.pi Set.univ (fun i : IX ⊕ (Fin (r - 1) × IZ) =>
          (grading (v - ((degT i : ℤ), par i))).toAddSubgroup)) f]
    refine AddSubmonoid.sum_mem _ fun v _ => AddSubmonoid.subset_closure ⟨v.1, ?_⟩
    have hv : ∀ i, (DirectSum.decompose (fun v : ℤ × ZMod 2 =>
        AddSubgroup.pi Set.univ (fun i : IX ⊕ (Fin (r - 1) × IZ) =>
          (grading (v - ((degT i : ℤ), par i))).toAddSubgroup)) f v :
            IX ⊕ (Fin (r - 1) × IZ) → coneBulkCompletedAlgebra data) i ∈
        grading (v.1 - (degT i : ℤ), v.2 - par i) := fun i =>
      (DirectSum.decompose (fun v : ℤ × ZMod 2 =>
        AddSubgroup.pi Set.univ (fun i : IX ⊕ (Fin (r - 1) × IZ) =>
          (grading (v - ((degT i : ℤ), par i))).toAddSubgroup)) f v).2 i (Set.mem_univ i)
    exact ⟨fun i => ⟨_, hv i⟩, fun i => ⟨_, hΨX _ _ _ hv i⟩, fun c i => ⟨_, hΨZ _ _ _ hv c i⟩⟩
  · exact hcomp w f hf vT vX vZ hvT hvX hvZ

end HodgeAtoms.BlowupCoefficientRings
