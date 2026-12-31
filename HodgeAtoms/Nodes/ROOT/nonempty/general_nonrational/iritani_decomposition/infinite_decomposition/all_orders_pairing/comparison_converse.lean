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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.projection_isometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.related_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.pairing_nondegenerate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.homogeneous_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.chamber_columns
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.enumeration_exponent

/-!
The comparison of Fourier coefficients determines the image of a section.
-/

public section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct DirectSum
namespace HodgeAtoms.BlowupCoefficientRings

local notation "Idx[" d "]" => (({a // Even (d a)} →₀ ℕ) × Finset {a // Odd (d a)})
local notation "H[" Y "]" => OrdinaryCohomologyRing (ComplexPoint (SmoothProjectiveComplexVariety.over Y)) ℂ

open scoped Classical in
/-- If the coefficient families of homogeneous sections `f` and `out` are related by the comparison,
and `Ψ` is onto and is given by the comparison, then `out` is the image of `f` under `Ψ`. -/
theorem eq_of_comparison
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
    (hone : parity 1 = 1) (hΨs : Function.Surjective Ψ)
    (hliX : LinearIndependent ℂ bX) (hspX : Submodule.span ℂ (Set.range bX) = ⊤)
    (hliZ : LinearIndependent ℂ bZ) (hspZ : Submodule.span ℂ (Set.range bZ) = ⊤)
    (w : ℤ) (f out : IX ⊕ (Fin (r - 1) × IZ) → coneBulkCompletedAlgebra data)
    (hf : ∀ i, ∃ p, f i ∈ grading (w - (degT i : ℤ), p))
    (houtX : ∀ i, ∃ p, out (.inl i) ∈ grading (w - (degX i : ℤ), p))
    (houtZ : ∀ c i, ∃ p, out (.inr (c, i)) ∈ grading (w - (r : ℤ) - (degZ i : ℤ), p))
    (vT : fourierTargetPositivePiece (ComplexPoint Xt.over) L J allowed
      (fun l => wt l.1 + l.2 * du) θ w)
    (vX : fourierTargetPositivePiece (ComplexPoint X.over) L J allowed
      (fun l => wt l.1 + l.2 * du) θ w)
    (vZ : Fin (r - 1) → fourierTargetPositivePiece (ComplexPoint C.over) L J allowed
      (fun l => wt l.1 + l.2 * du) θ (w - r))
    (hvT : ∀ β ν z k, (vT.val (val β, k) (E ν)).coeff z =
      sgn ν • ∑ i, coeffS z k (coneBulkCoefficient data β ν (f i)) • bT i)
    (hvX : ∀ β ν z k, (vX.val (val β, k) (E ν)).coeff z =
      sgn ν • ∑ i, coeffS z k (coneBulkCoefficient data β ν (out (.inl i))) • bX i)
    (hvZ : ∀ c β ν z k, ((vZ c).val (val β, k) (E ν)).coeff z =
      sgn ν • ∑ i, coeffS z k (coneBulkCoefficient data β ν (out (.inr (c, i)))) • bZ i)
    (hrel : Comp w vT.val vX.val fun c => (vZ c).val) : out = Ψ f := by
  classical
  obtain ⟨hAnti⟩ := nonempty_hasAntidiagonal_of_energy energy hfin
  obtain ⟨_, _, _, hrange⟩ := enumeration_exponent_facts e θ hθ E hE
  have hbulk : ∀ ν : Idx[d], (E ν).sum (fun j m => (m : ℤ) * θ j) =
      ν.1.sum (fun n m => (m : ℤ) * (2 - (d n.val : ℤ))) + ∑ n ∈ ν.2, (2 - (d n.val : ℤ)) := by
    intro ν
    have h1 := enumerationExponent_sum (d := d) e θ ν
    simp only [nsmul_eq_mul, hθ] at h1
    rw [hE]
    exact h1
  have hHom : ∀ (w : ℤ) x, (∃ p, x ∈ grading (w, p)) → ∀ β ν z k,
      coeffS z k (coneBulkCoefficient data β ν x) ≠ 0 →
      degM β + (E ν).sum (fun j m => (m : ℤ) * θ j) + 2 * (z : ℤ) + k * du = w := by
    rintro w x ⟨p, hx⟩ β ν z k hne
    have h1 := hgr _ _ hx β ν z k hne
    rw [hbulk]
    linarith
  have hsupp : ∀ (Y : SmoothProjectiveComplexVariety) (u : ℤ)
      (v : fourierTargetPositivePiece (ComplexPoint Y.over) L J allowed
        (fun l => wt l.1 + l.2 * du) θ u) l m, v.val l m ≠ 0 →
      l.1 ∈ Set.range val ∧ m ∈ Set.range E := by
    intro Y u v l m hne
    have h1 := support_of_mem_fourierTargetPositivePiece v.property l m hne
    exact ⟨(hallowed l).1 h1.1, hrange m h1.2⟩
  have hreal : ∀ (Y : SmoothProjectiveComplexVariety) {K : Type} [Fintype K] (b : K → H[Y])
      (deg : K → ℕ), (∀ i, ∃ α, b i = DirectSum.of _ (deg i) α) →
      ∀ (w : ℤ) (f : K → coneBulkCompletedAlgebra data),
        (∀ i, ∃ p, f i ∈ grading (w - (deg i : ℤ), p)) →
      ∃ v : fourierTargetPositivePiece (ComplexPoint Y.over) L J allowed
          (fun l => wt l.1 + l.2 * du) θ w,
        (∀ β ν z k, (v.val (val β, k) (E ν)).coeff z =
          sgn ν • ∑ i, coeffS z k (coneBulkCoefficient data β ν (f i)) • b i) ∧
        ∀ l m, v.val l m ≠ 0 → l.1 ∈ Set.range val ∧ m ∈ Set.range E :=
    fun Y _ _ b deg hb w f hf => exists_targetFamily_of_sections data coeffS val hval e θ hθ E hE sgn wt
      hwt du hdu allowed (fun β k => (hallowed _).2 ⟨β, rfl⟩) Y b deg hb w f fun i => hHom _ _ (hf i)
  have hiso := isometry_of_comparison data coeffS hS hext energy hfin val hval hvadd e θ hθ E hE sgn hsgn
    wt hwt du hdu allowed hallowed Xt X C grading hgr bT degT bX degX bZ degZ par Ψ Comp hcomp zNeg
    parity hz hp hbT hbX hbZ hΨX hΨZ ks hks term hterm hterm0 hpair
  have hout : ∀ g : IX ⊕ (Fin (r - 1) × IZ) → coneBulkCompletedAlgebra data,
      gradedPairingExtension (A := coneBulkCompletedAlgebra data) (ordinaryPoincarePairing Xt)
          zNeg parity (∑ i, bT i ⊗ₜ[ℂ] f i) (∑ i, bT i ⊗ₜ[ℂ] g i) =
      gradedPairingExtension (A := coneBulkCompletedAlgebra data) (ordinaryPoincarePairing X)
          zNeg parity (∑ i, bX i ⊗ₜ[ℂ] out (.inl i)) (∑ i, bX i ⊗ₜ[ℂ] Ψ g (.inl i)) +
        ∑ a, gradedPairingExtension (A := coneBulkCompletedAlgebra data) (ordinaryPoincarePairing C)
          zNeg parity (∑ i, bZ i ⊗ₜ[ℂ] out (.inr (a, i))) (∑ i, bZ i ⊗ₜ[ℂ] Ψ g (.inr (a, i))) := by
    intro g
    refine AddSubmonoid.closure_induction (motive := fun g _ =>
      gradedPairingExtension (A := coneBulkCompletedAlgebra data) (ordinaryPoincarePairing Xt)
          zNeg parity (∑ i, bT i ⊗ₜ[ℂ] f i) (∑ i, bT i ⊗ₜ[ℂ] g i) =
      gradedPairingExtension (A := coneBulkCompletedAlgebra data) (ordinaryPoincarePairing X)
          zNeg parity (∑ i, bX i ⊗ₜ[ℂ] out (.inl i)) (∑ i, bX i ⊗ₜ[ℂ] Ψ g (.inl i)) +
        ∑ a, gradedPairingExtension (A := coneBulkCompletedAlgebra data) (ordinaryPoincarePairing C)
          zNeg parity (∑ i, bZ i ⊗ₜ[ℂ] out (.inr (a, i))) (∑ i, bZ i ⊗ₜ[ℂ] Ψ g (.inr (a, i)))) ?_ ?_ ?_
      (mem_closure_homogeneous_sections grading degT par g)
    · rintro g ⟨w', p, hg⟩
      obtain ⟨vT', hvT', hvT0'⟩ := hreal Xt bT degT hbT w' g fun i => ⟨_, hg i⟩
      obtain ⟨vX', hvX', hvX0'⟩ := hreal X bX degX hbX w' (fun i => Ψ g (.inl i))
        fun i => ⟨_, hΨX w' p g hg i⟩
      choose vZ' hvZ' hvZ0' using fun c => hreal C bZ degZ hbZ (w' - r)
        (fun i => Ψ g (.inr (c, i))) fun i => ⟨_, hΨZ w' p g hg c i⟩
      have hc' := hcomp w' g (fun i => ⟨_, hg i⟩) vT' vX' vZ' hvT' hvX' hvZ'
      exact pairing_eq_of_related_families data coeffS hS hext val hval hvadd e θ hθ E hE sgn hsgn
        wt hwt du zNeg parity hz hp Xt X C (r : ℤ) bT degT hbT bX degX hbX bZ degZ hbZ
        (fun w x => ∃ p, x ∈ grading (w, p)) hHom ks hks term hterm hterm0 w f out g (Ψ g) hf
        houtX houtZ vT.val vT'.val vX.val vX'.val (fun a => (vZ a).val) (fun a => (vZ' a).val)
        hvT hvT' hvX hvX' hvZ hvZ' (hsupp Xt _ vT) hvT0' (hsupp X _ vX) hvX0'
        (fun a => hsupp C _ (vZ a)) hvZ0' (hpair w w' _ _ _ _ _ _ hrel hc')
    · simp
    · intro g g' _ _ h h'
      simp only [map_add, Pi.add_apply, TensorProduct.tmul_add, Finset.sum_add_distrib] at h h' ⊢
      rw [h, h']
      abel
  have hzero : ∀ y : IX ⊕ (Fin (r - 1) × IZ) → coneBulkCompletedAlgebra data,
      gradedPairingExtension (A := coneBulkCompletedAlgebra data) (ordinaryPoincarePairing X)
          zNeg parity (∑ i, bX i ⊗ₜ[ℂ] (out - Ψ f) (.inl i)) (∑ i, bX i ⊗ₜ[ℂ] y (.inl i)) +
        ∑ a, gradedPairingExtension (A := coneBulkCompletedAlgebra data) (ordinaryPoincarePairing C)
          zNeg parity (∑ i, bZ i ⊗ₜ[ℂ] (out - Ψ f) (.inr (a, i))) (∑ i, bZ i ⊗ₜ[ℂ] y (.inr (a, i))) = 0 := by
    intro y
    obtain ⟨g, rfl⟩ := hΨs y
    have h1 := sub_eq_zero.2 ((hout g).symm.trans (hiso f g))
    rw [← h1]
    simp only [Pi.sub_apply, TensorProduct.tmul_sub, Finset.sum_sub_distrib, map_sub,
      LinearMap.sub_apply]
    abel
  have hX0 := section_eq_zero_of_pairing_eq_zero data coeffS hext zNeg parity hz hone X bX degX hbX
    hliX hspX (fun i => (out - Ψ f) (.inl i)) fun g => by
      have h1 := hzero (Sum.elim g 0)
      simpa using h1
  have hZ0 := fun c => section_eq_zero_of_pairing_eq_zero data coeffS hext zNeg parity hz hone C bZ
    degZ hbZ hliZ hspZ (fun i => (out - Ψ f) (.inr (c, i))) fun g => by
      have h1 := hzero (Sum.elim 0 fun q => if q.1 = c then g q.2 else 0)
      simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, TensorProduct.tmul_zero,
        Finset.sum_const_zero, map_zero, zero_add] at h1
      rw [Finset.sum_eq_single c] at h1
      · simpa using h1
      · intro a _ ha
        simp [ha]
      · intro h
        exact absurd (Finset.mem_univ c) h
  refine sub_eq_zero.1 (funext fun i => ?_)
  rcases i with i | ⟨c, i⟩
  · exact congrFun hX0 i
  · exact congrFun (hZ0 c) i

end HodgeAtoms.BlowupCoefficientRings
