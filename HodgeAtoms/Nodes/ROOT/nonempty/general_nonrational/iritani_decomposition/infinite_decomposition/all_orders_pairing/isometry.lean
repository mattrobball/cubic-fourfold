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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.related_pairing

/-!
The graded pairings of the blowup and of the direct sum agree under a map that is described by a
comparison of Fourier coefficients, once the pairings of all orders agree.
-/

public section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct DirectSum
namespace HodgeAtoms.BlowupCoefficientRings

local notation "Idx[" d "]" => (({a // Even (d a)} →₀ ℕ) × Finset {a // Odd (d a)})
local notation "H[" Y "]" => OrdinaryCohomologyRing (ComplexPoint (SmoothProjectiveComplexVariety.over Y)) ℂ

open scoped Classical in
/-- Let `Ψ` be a map of the free module over the completed ring that sends homogeneous sections of
the blowup to homogeneous sections of the direct sum, and suppose that the coefficient families of
a homogeneous section and of its image are always related by `Comp`. If the pairings of all orders
of related families agree, then `Ψ` respects the graded pairings. -/
theorem pairing_eq_of_comparison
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
    (wt : L → ℤ) (hwt : ∀ β, wt (val β) = degM β) (du : ℤ) (hdu : du < 0)
    (allowed : L × ℤ → Prop) (hallowed : ∀ β k, allowed (val β, k))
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
    (Ψ : (IX ⊕ (A × IZ) → coneBulkCompletedAlgebra data) →+
      (IX ⊕ (A × IZ) → coneBulkCompletedAlgebra data))
    (hdec : ∀ f : IX ⊕ (A × IZ) → coneBulkCompletedAlgebra data,
      f ∈ AddSubmonoid.closure {f' | ∃ w : ℤ, (∀ i, Hom (w - degT i) (f' i)) ∧
        (∀ i, Hom (w - degX i) (Ψ f' (.inl i))) ∧
        ∀ a i, Hom (w - ρ - degZ i) (Ψ f' (.inr (a, i)))})
    (Comp : ℤ → (L × ℤ → (J →₀ ℕ) → Polynomial H[Xt]) → (L × ℤ → (J →₀ ℕ) → Polynomial H[X]) →
      (A → L × ℤ → (J →₀ ℕ) → Polynomial H[C]) → Prop)
    (hcomp : ∀ w f, (∀ i, Hom (w - degT i) (f i)) → (∀ i, Hom (w - degX i) (Ψ f (.inl i))) →
      (∀ a i, Hom (w - ρ - degZ i) (Ψ f (.inr (a, i)))) →
      ∀ (vT : fourierTargetPositivePiece (ComplexPoint Xt.over) L J allowed
            (fun l => wt l.1 + l.2 * du) θ w)
        (vX : fourierTargetPositivePiece (ComplexPoint X.over) L J allowed
            (fun l => wt l.1 + l.2 * du) θ w)
        (vZ : A → fourierTargetPositivePiece (ComplexPoint C.over) L J allowed
            (fun l => wt l.1 + l.2 * du) θ (w - ρ)),
        (∀ β ν z k, (vT.val (val β, k) (E ν)).coeff z =
          sgn ν • ∑ i, coeffS z k (coneBulkCoefficient data β ν (f i)) • bT i) →
        (∀ β ν z k, (vX.val (val β, k) (E ν)).coeff z =
          sgn ν • ∑ i, coeffS z k (coneBulkCoefficient data β ν (Ψ f (.inl i))) • bX i) →
        (∀ a β ν z k, ((vZ a).val (val β, k) (E ν)).coeff z =
          sgn ν • ∑ i, coeffS z k (coneBulkCoefficient data β ν (Ψ f (.inr (a, i)))) • bZ i) →
        Comp w vT.val vX.val fun a => (vZ a).val)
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
    (hpair : ∀ w w' f f' u u' h h', Comp w f u h → Comp w' f' u' h' → ∀ l m k,
      (Function.support (term Xt f f' w l m k)).Finite ∧
      (Function.support (term X u u' w l m k)).Finite ∧
      (∀ a, (Function.support (term C (h a) (h' a) (w - ρ) l m k)).Finite) ∧
      ∑ᶠ x, term Xt f f' w l m k x =
        ∑ᶠ x, term X u u' w l m k x + ∑ a, ∑ᶠ x, term C (h a) (h' a) (w - ρ) l m k x)
    (f g : IX ⊕ (A × IZ) → coneBulkCompletedAlgebra data) :
    gradedPairingExtension (A := coneBulkCompletedAlgebra data) (ordinaryPoincarePairing Xt)
        zNeg parity (∑ i, bT i ⊗ₜ[ℂ] f i) (∑ i, bT i ⊗ₜ[ℂ] g i) =
      gradedPairingExtension (A := coneBulkCompletedAlgebra data) (ordinaryPoincarePairing X)
          zNeg parity (∑ i, bX i ⊗ₜ[ℂ] Ψ f (.inl i)) (∑ i, bX i ⊗ₜ[ℂ] Ψ g (.inl i)) +
        ∑ a, gradedPairingExtension (A := coneBulkCompletedAlgebra data) (ordinaryPoincarePairing C)
          zNeg parity (∑ i, bZ i ⊗ₜ[ℂ] Ψ f (.inr (a, i))) (∑ i, bZ i ⊗ₜ[ℂ] Ψ g (.inr (a, i))) := by
  have hreal : ∀ (Y : SmoothProjectiveComplexVariety) {K : Type} [Fintype K] (b : K → H[Y])
      (deg : K → ℕ), (∀ i, ∃ α, b i = DirectSum.of _ (deg i) α) →
      ∀ (w : ℤ) (f : K → coneBulkCompletedAlgebra data), (∀ i, Hom (w - deg i) (f i)) →
      ∃ v : fourierTargetPositivePiece (ComplexPoint Y.over) L J allowed
          (fun l => wt l.1 + l.2 * du) θ w,
        (∀ β ν z k, (v.val (val β, k) (E ν)).coeff z =
          sgn ν • ∑ i, coeffS z k (coneBulkCoefficient data β ν (f i)) • b i) ∧
        ∀ l m, v.val l m ≠ 0 → l.1 ∈ Set.range val ∧ m ∈ Set.range E :=
    fun Y _ _ b deg hb w f hf => exists_targetFamily_of_sections data coeffS val hval e θ hθ E hE sgn wt
      hwt du hdu allowed hallowed Y b deg hb w f fun i => hHom _ _ (hf i)
  let T₁ (f g : IX ⊕ (A × IZ) → coneBulkCompletedAlgebra data) : coneBulkCompletedAlgebra data :=
    gradedPairingExtension (A := coneBulkCompletedAlgebra data) (ordinaryPoincarePairing Xt)
      zNeg parity (∑ i, bT i ⊗ₜ[ℂ] f i) (∑ i, bT i ⊗ₜ[ℂ] g i)
  let T₂ (f g : IX ⊕ (A × IZ) → coneBulkCompletedAlgebra data) : coneBulkCompletedAlgebra data :=
    gradedPairingExtension (A := coneBulkCompletedAlgebra data) (ordinaryPoincarePairing X)
        zNeg parity (∑ i, bX i ⊗ₜ[ℂ] Ψ f (.inl i)) (∑ i, bX i ⊗ₜ[ℂ] Ψ g (.inl i)) +
      ∑ a, gradedPairingExtension (A := coneBulkCompletedAlgebra data) (ordinaryPoincarePairing C)
        zNeg parity (∑ i, bZ i ⊗ₜ[ℂ] Ψ f (.inr (a, i))) (∑ i, bZ i ⊗ₜ[ℂ] Ψ g (.inr (a, i)))
  change T₁ f g = T₂ f g
  refine AddSubmonoid.closure_induction (motive := fun f _ => T₁ f g = T₂ f g) ?_ ?_ ?_ (hdec f)
  · rintro f ⟨w, hf, hfX, hfZ⟩
    refine AddSubmonoid.closure_induction (motive := fun g _ => T₁ f g = T₂ f g) ?_ ?_ ?_
      (hdec g)
    · rintro g ⟨w', hg, hgX, hgZ⟩
      obtain ⟨vT, hvT, hvT0⟩ := hreal Xt bT degT hbT w f hf
      obtain ⟨vX, hvX, hvX0⟩ := hreal X bX degX hbX w (fun i => Ψ f (.inl i)) hfX
      choose vZ hvZ hvZ0 using fun a =>
        hreal C bZ degZ hbZ (w - ρ) (fun i => Ψ f (.inr (a, i))) (hfZ a)
      obtain ⟨vT', hvT', hvT0'⟩ := hreal Xt bT degT hbT w' g hg
      obtain ⟨vX', hvX', hvX0'⟩ := hreal X bX degX hbX w' (fun i => Ψ g (.inl i)) hgX
      choose vZ' hvZ' hvZ0' using fun a =>
        hreal C bZ degZ hbZ (w' - ρ) (fun i => Ψ g (.inr (a, i))) (hgZ a)
      have hc := hcomp w f hf hfX hfZ vT vX vZ hvT hvX hvZ
      have hc' := hcomp w' g hg hgX hgZ vT' vX' vZ' hvT' hvX' hvZ'
      exact pairing_eq_of_related_families data coeffS hS hext val hval hvadd e θ hθ E hE sgn hsgn
        wt hwt du zNeg parity hz hp Xt X C ρ bT degT hbT bX degX hbX bZ degZ hbZ Hom hHom ks hks
        term hterm hterm0 w f (Ψ f) g (Ψ g) hf hfX hfZ vT.val vT'.val vX.val vX'.val
        (fun a => (vZ a).val) (fun a => (vZ' a).val) hvT hvT' hvX hvX' hvZ hvZ' hvT0 hvT0' hvX0
        hvX0' hvZ0 hvZ0' (hpair w w' _ _ _ _ _ _ hc hc')
    · simp [T₁, T₂]
    · intro g g' _ _ h h'
      simp only [T₁, T₂, map_add, Pi.add_apply, TensorProduct.tmul_add,
        Finset.sum_add_distrib] at h h' ⊢
      rw [h, h']
      abel
  · simp [T₁, T₂]
  · intro f f' _ _ h h'
    simp only [T₁, T₂, map_add, LinearMap.add_apply, Pi.add_apply, TensorProduct.tmul_add,
      Finset.sum_add_distrib] at h h' ⊢
    rw [h, h']
    abel

end HodgeAtoms.BlowupCoefficientRings
