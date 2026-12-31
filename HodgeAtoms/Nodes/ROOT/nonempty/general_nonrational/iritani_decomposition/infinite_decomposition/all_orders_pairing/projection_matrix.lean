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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.comparison_converse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.pairing_nondegenerate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.laurent_ext
import HodgeAtoms.Nodes.Concepts.PiGradedDecomposition
import HodgeAtoms.Nodes.Concepts.HomogeneousUnitInverse

/-!
The matrix `Φ A⁻¹` of the completed Fourier projections: it is invertible and homogeneous, it is
given by the comparison of Fourier coefficients, and it respects the graded pairings.
-/

public section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct DirectSum
namespace HodgeAtoms.BlowupCoefficientRings

local notation "Idx[" d "]" => (({a // Even (d a)} →₀ ℕ) × Finset {a // Odd (d a)})
local notation "H[" Y "]" => OrdinaryCohomologyRing (ComplexPoint (SmoothProjectiveComplexVariety.over Y)) ℂ

/-- If `A` and `Φ` are invertible and homogeneous of degree zero, and the inverse of `Φ` is
homogeneous, then `Φ A⁻¹` is invertible with inverse `A Φ⁻¹`, and both are homogeneous. -/
theorem unit_quotient_facts {ι R N : Type*} [DecidableEq ι] [AddGroup ι] [Semiring R]
    [AddCommGroup N] [Module R N] {ℳ 𝒩 : ι → AddSubgroup N} [DirectSum.Decomposition ℳ]
    {A Φ : Module.End R N} (hA : IsUnit A) (hΦ : IsUnit Φ)
    (hHomA : LinearMap.IsHomogeneous A ℳ ℳ 0) (hHomΦ : LinearMap.IsHomogeneous Φ ℳ 𝒩 0)
    (hHomΦinv : LinearMap.IsHomogeneous (Ring.inverse Φ) 𝒩 ℳ 0) :
    IsUnit (Φ * Ring.inverse A) ∧
      (Φ * Ring.inverse A) * (A * Ring.inverse Φ) = 1 ∧
      (A * Ring.inverse Φ) * (Φ * Ring.inverse A) = 1 ∧
      LinearMap.IsHomogeneous (Φ * Ring.inverse A) ℳ 𝒩 0 ∧
      LinearMap.IsHomogeneous (A * Ring.inverse Φ) 𝒩 ℳ 0 := by
  have h1 : LinearMap.IsHomogeneous (Ring.inverse A) ℳ ℳ 0 := homogeneous_ringInverse hHomA hA
  refine ⟨hΦ.mul hA.ringInverse, ?_, ?_, ?_, ?_⟩
  · rw [mul_assoc, ← mul_assoc (Ring.inverse A), Ring.inverse_mul_cancel A hA, one_mul,
      Ring.mul_inverse_cancel Φ hΦ]
  · rw [mul_assoc, ← mul_assoc (Ring.inverse Φ), Ring.inverse_mul_cancel Φ hΦ, one_mul,
      Ring.mul_inverse_cancel A hA]
  · have h2 := hHomΦ.comp h1
    rw [add_zero] at h2
    exact h2
  · have h2 := hHomA.comp hHomΦinv
    rw [add_zero] at h2
    exact h2

open scoped Classical in
/-- Let the columns of the matrices `A` and `Φ` be the coefficients of the completed Fourier
projections of points of the source, let both be invertible and homogeneous, and suppose that the
pairings of all orders of related coefficient families agree. Then the coefficient families of a
homogeneous section `f` and of a homogeneous section `out` are related by the comparison of
Fourier coefficients exactly when `out = Φ A⁻¹ f`, and `Φ A⁻¹` respects the graded pairings. The completed ring, its coefficients and the degree functions are variables,
tied to the cone-bulk completion by `hR`, so that the lemma can be used in either notation. -/
theorem projection_matrix_comparison_and_isometry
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
    (hsep : ∀ x y : S, (∀ z k, coeffS z k x = coeffS z k y) → x = y)
    {𝓡 : AlgCat ℂ} (cf : ℕ → ℤ → M → Idx[d] → 𝓡 → ℂ)
    (hR : (⟨𝓡, cf⟩ : Σ' R : AlgCat ℂ, ℕ → ℤ → M → Idx[d] → R → ℂ) =
      ⟨coneBulkCompletedAlgebra data,
        fun z k β ν x => coeffS z k (coneBulkCoefficient data β ν x)⟩)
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
    (deg : L × ℤ → ℤ) (hdeg : ∀ l, deg l = wt l.1 + l.2 * du) (Ct : Set L) (sub : L → L × ℤ) (hsub : Function.Injective sub)
    (hsubC : ∀ x ∈ Ct, (sub x).1 ∈ Set.range val) (chamberDegree : L × ℤ → ℤ)
    (chamber : L × ℤ → Prop) (hchamber : ∀ l, chamber l ↔ l.1 ∈ Ct ∧ l.2 = 0)
    (Xt X C : SmoothProjectiveComplexVariety) {V : Type} [AddCommGroup V] [Module ℂ V]
    {G : Σ' (carrier : ℤ → Submodule ℂ V) (levels : ∀ w, ℕ → Submodule ℂ (carrier w)),
      ∀ w, Antitone (levels w)} {r : ℕ}
    (maps : FourierProjectionMaps G
      (fourierTargetPositivePiece (ComplexPoint Xt.over) L J chamber
        chamberDegree θ)
      (fourierTargetPositivePiece (ComplexPoint X.over) L J allowed
        deg θ)
      (fourierTargetPositivePiece (ComplexPoint C.over) L J allowed
        deg θ) r)
    (grading : ℤ × ZMod 2 → Submodule ℤ (𝓡))
    [GradedRing grading]
    (hgr : ∀ w x, x ∈ grading w → ∀ β (ν : Idx[d]) z k,
      (cf z k β ν x) ≠ 0 →
        degM β + (ν.1.sum (fun n m => (m : ℤ) * (2 - (d n.val : ℤ))) +
          ∑ n ∈ ν.2, (2 - (d n.val : ℤ))) + 2 * (z : ℤ) + k * du = w.1)
    {IX IZ : Type} [Fintype IX] [Fintype IZ]
    (bT : IX ⊕ (Fin (r - 1) × IZ) → H[Xt]) (degT : IX ⊕ (Fin (r - 1) × IZ) → ℕ)
    (bX : IX → H[X]) (bZ : IZ → H[C])
    (par : IX ⊕ (Fin (r - 1) × IZ) → ZMod 2)
    (t : ∀ i : IX ⊕ (Fin (r - 1) × IZ), (TauCeti.ModuleTower.quotients (R := ℂ)
      (M := G.1 (degT i : ℤ)) (G.2.1 (degT i : ℤ)) (G.2.2 (degT i : ℤ))).lim)
    (bR : IX ⊕ (Fin (r - 1) × IZ) → IX ⊕ (Fin (r - 1) × IZ) → 𝓡)
    (hbR : ∀ i, bR i = Pi.basisFun 𝓡 _ i)
    (A Φ : Module.End (𝓡)
      (IX ⊕ (Fin (r - 1) × IZ) → 𝓡)) (hA : IsUnit A)
    (hΦ : IsUnit Φ) (degB : IX ⊕ (Fin (r - 1) × IZ) → ℤ) (degX : IX → ℕ) (degZ : IZ → ℕ)
    (hdX : ∀ i, degB (.inl i) = degX i) (hdZ : ∀ c i, degB (.inr (c, i)) = degZ i + (r : ℤ))
    {gT gB : ℤ × ZMod 2 → AddSubgroup (IX ⊕ (Fin (r - 1) × IZ) → 𝓡)}
    (hgT : ∀ w f, f ∈ gT w ↔ ∀ i, f i ∈ grading (w.1 - (degT i : ℤ), w.2 - par i))
    (hgB : ∀ w f, f ∈ gB w ↔ ∀ i, f i ∈ grading (w.1 - degB i, w.2 - par i))
    (hHomA : LinearMap.IsHomogeneous A gT gT 0) (hHomΦ : LinearMap.IsHomogeneous Φ gT gB 0)
    (hT : ∀ i, ∀ a : L × ℤ → (J →₀ ℕ) → Polynomial H[Xt],
      FourierCoefficientReindex (fun l : L × ℤ => sub l.1) (maps.blowup (degT i : ℤ) (t i)).val a →
      ∀ β ν z k, (a (val β, k) (E ν)).coeff z =
        sgn ν • ∑ j, (cf z k β ν
          (A (bR i) j)) • bT j)
    (hX : ∀ i β ν z k, ((maps.base (degT i : ℤ) (t i)).val (val β, k) (E ν)).coeff z =
      sgn ν • ∑ j, (cf z k β ν
        (Φ (bR i) (.inl j))) • bX j)
    (hZ : ∀ i c β ν z k, ((maps.center c (degT i : ℤ) (t i)).val (val β, k) (E ν)).coeff z =
      sgn ν • ∑ j, (cf z k β ν
        (Φ (bR i) (.inr (c, j)))) • bZ j)
    (zNeg parity : 𝓡 →ₗ[ℂ] 𝓡)
    (hz : ∀ β ν z k x, (cf z k β ν (zNeg x)) =
      (-1 : ℂ) ^ z * (cf z k β ν x))
    (hp : ∀ (β : M) (ν : Idx[d]) z k x, (cf z k β ν (parity x)) =
      (-1 : ℂ) ^ ν.2.card * (cf z k β ν x))
    (hpar : ∀ w x, x ∈ grading w → ∀ (β : M) (ν : Idx[d]) z k,
      (cf z k β ν x) ≠ 0 → ((ν.2.card : ℕ) : ZMod 2) = w.2)
    (hbT : ∀ i, ∃ α, bT i = DirectSum.of _ (degT i) α)
    (hbX : ∀ i, ∃ α, bX i = DirectSum.of _ (degX i) α)
    (hbZ : ∀ i, ∃ α, bZ i = DirectSum.of _ (degZ i) α)
    (hliX : LinearIndependent ℂ bX) (hspX : Submodule.span ℂ (Set.range bX) = ⊤)
    (hliZ : LinearIndependent ℂ bZ) (hspZ : Submodule.span ℂ (Set.range bZ) = ⊤)
    (ks : ℤ → L × ℤ → (J →₀ ℕ) → (J →₀ ℕ) → ℂ)
    (hks : ∀ w l m₁ m₂, ks w l m₁ m₂ =
      ((bulkKoszulSign θ (m₁.toMultiset.sort (· ≤ ·) ++ m₂.toMultiset.sort (· ≤ ·)).get : ℤ) : ℂ) *
        (-1 : ℂ) ^ (m₂.sum (fun j m => (m : ℤ) * θ j) *
          (w - deg l - m₁.sum (fun j m => (m : ℤ) * θ j))))
    (term : ∀ Y : SmoothProjectiveComplexVariety, (L × ℤ → (J →₀ ℕ) → Polynomial H[Y]) →
      (L × ℤ → (J →₀ ℕ) → Polynomial H[Y]) → ℤ → L → (J →₀ ℕ) → ℤ →
      (L × ℤ) × (L × ℤ) × (J →₀ ℕ) × (J →₀ ℕ) → Polynomial ℂ)
    (hterm : ∀ Y f g w l m k x, (∀ j, Odd (θ j) → m j ≤ 1) → x.1.1 + x.2.1.1 = l →
      x.1.2 + x.2.1.2 = k → x.2.2.1 + x.2.2.2 = m → term Y f g w l m k x =
        ks w x.1 x.2.2.1 x.2.2.2 • zPoincarePairing Y (f x.1 x.2.2.1) (g x.2.1 x.2.2.2))
    (hterm0 : ∀ Y f g w l m k x, ¬ (x.1.1 + x.2.1.1 = l ∧ x.1.2 + x.2.1.2 = k ∧
      x.2.2.1 + x.2.2.2 = m) → term Y f g w l m k x = 0)
    (hpair : ∀ w w' f f' u u' h h', LaurentFourierComparison maps (fun l => sub l.1) {l | allowed l}
        deg θ w f u h →
      LaurentFourierComparison maps (fun l => sub l.1) {l | allowed l}
        deg θ w' f' u' h' → ∀ l m k,
      (Function.support (term Xt f f' w l m k)).Finite ∧
      (Function.support (term X u u' w l m k)).Finite ∧
      (∀ a, (Function.support (term C (h a) (h' a) (w - (r : ℤ)) l m k)).Finite) ∧
      ∑ᶠ x, term Xt f f' w l m k x =
        ∑ᶠ x, term X u u' w l m k x + ∑ a, ∑ᶠ x, term C (h a) (h' a) (w - (r : ℤ)) l m k x) :
    (∀ (w : ℤ) (f out : IX ⊕ (Fin (r - 1) × IZ) → 𝓡),
      (∀ i, ∃ p, f i ∈ grading (w - (degT i : ℤ), p)) →
      (∀ i, ∃ p, out i ∈ grading (w - degB i, p)) →
    ∀ (vT : fourierTargetPositivePiece (ComplexPoint Xt.over) L J allowed
      deg θ w)
    (vX : fourierTargetPositivePiece (ComplexPoint X.over) L J allowed
      deg θ w)
    (vZ : Fin (r - 1) → fourierTargetPositivePiece (ComplexPoint C.over) L J allowed
      deg θ (w - r)),
      (∀ β ν z k, (vT.val (val β, k) (E ν)).coeff z =
      sgn ν • ∑ i, (cf z k β ν (f i)) • bT i) →
      (∀ β ν z k, (vX.val (val β, k) (E ν)).coeff z =
      sgn ν • ∑ i, (cf z k β ν
        (out (.inl i))) • bX i) →
      (∀ c β ν z k, ((vZ c).val (val β, k) (E ν)).coeff z =
      sgn ν • ∑ i, (cf z k β ν
        (out (.inr (c, i)))) • bZ i) →
      (LaurentFourierComparison maps (fun l => sub l.1) {l | allowed l}
        deg θ w vT.val vX.val (fun c => (vZ c).val) ↔
        out = (Φ * Ring.inverse A) f)) ∧
    (∀ f g : IX ⊕ (Fin (r - 1) × IZ) → 𝓡,
    gradedPairingExtension (A := 𝓡) (ordinaryPoincarePairing Xt)
        zNeg parity (∑ i, bT i ⊗ₜ[ℂ] f i) (∑ i, bT i ⊗ₜ[ℂ] g i) =
      gradedPairingExtension (A := 𝓡) (ordinaryPoincarePairing X)
          zNeg parity (∑ i, bX i ⊗ₜ[ℂ] (Φ * Ring.inverse A) f (.inl i)) (∑ i, bX i ⊗ₜ[ℂ] (Φ * Ring.inverse A) g (.inl i)) +
        ∑ a, gradedPairingExtension (A := 𝓡) (ordinaryPoincarePairing C)
          zNeg parity (∑ i, bZ i ⊗ₜ[ℂ] (Φ * Ring.inverse A) f (.inr (a, i))) (∑ i, bZ i ⊗ₜ[ℂ] (Φ * Ring.inverse A) g (.inr (a, i)))) := by
  classical
  cases hR
  obtain rfl : deg = fun l => wt l.1 + l.2 * du := funext hdeg
  obtain rfl : chamber = fun l => l.1 ∈ Ct ∧ l.2 = 0 := funext fun l => propext (hchamber l)
  obtain rfl : bR = fun i => Pi.basisFun _ _ i := funext hbR
  have hext := coneBulk_eq_of_coefficients data coeffS hsep
  obtain rfl : gT = (fun w : ℤ × ZMod 2 =>
      (Submodule.pi Set.univ (fun i => grading (w.1 - (degT i : ℤ), w.2 - par i))).toAddSubgroup) :=
    funext fun w => AddSubgroup.ext fun f =>
      (hgT w f).trans ⟨fun h i _ => h i, fun h i => h i (Set.mem_univ i)⟩
  obtain rfl : gB = (fun w : ℤ × ZMod 2 =>
      (Submodule.pi Set.univ (fun i => grading (w.1 - degB i, w.2 - par i))).toAddSubgroup) :=
    funext fun w => AddSubgroup.ext fun f =>
      (hgB w f).trans ⟨fun h i _ => h i, fun h i => h i (Set.mem_univ i)⟩
  haveI hD : DirectSum.Decomposition (fun w : ℤ × ZMod 2 =>
      (Submodule.pi Set.univ (fun i => grading (w.1 - (degT i : ℤ), w.2 - par i))).toAddSubgroup) :=
    HodgeAtoms.Nodes.Concepts.PiGradedDecomposition.piGradedDecomposition grading
      (fun i => ((degT i : ℤ), par i))
  have hInv : LinearMap.IsHomogeneous (Ring.inverse A) (fun w : ℤ × ZMod 2 =>
      (Submodule.pi Set.univ (fun i => grading (w.1 - (degT i : ℤ), w.2 - par i))).toAddSubgroup) (fun w : ℤ × ZMod 2 =>
      (Submodule.pi Set.univ (fun i => grading (w.1 - (degT i : ℤ), w.2 - par i))).toAddSubgroup) 0 := homogeneous_ringInverse hHomA hA
  have hAinv : ∀ w p f, (∀ i, f i ∈ grading (w - (degT i : ℤ), p - par i)) →
      ∀ i, Ring.inverse A f i ∈ grading (w - (degT i : ℤ), p - par i) := by
    intro w p f hf i
    have h1 : Ring.inverse A f ∈ (fun w : ℤ × ZMod 2 =>
      (Submodule.pi Set.univ (fun i => grading (w.1 - (degT i : ℤ), w.2 - par i))).toAddSubgroup) ((w, p) + 0) := hInv.map_mem (x := f) (fun i _ => hf i)
    rw [add_zero] at h1
    exact h1 i (Set.mem_univ i)
  have hΨ : ∀ w p f, (∀ i, f i ∈ grading (w - (degT i : ℤ), p - par i)) →
      ∀ i, (Φ * Ring.inverse A) f i ∈ grading (w - degB i, p - par i) := by
    intro w p f hf i
    have h1 : Φ (Ring.inverse A f) ∈ (fun w : ℤ × ZMod 2 =>
      (Submodule.pi Set.univ (fun i => grading (w.1 - degB i, w.2 - par i))).toAddSubgroup) ((w, p) + 0) :=
      hHomΦ.map_mem (x := Ring.inverse A f) (fun i _ => hAinv w p f hf i)
    rw [add_zero] at h1
    exact h1 i (Set.mem_univ i)
  have hcmp := comparison_of_projections data coeffS hS hbd hfinz energy hfin val hval hvadd e θ hθ
    E hE sgn hsgn wt hwt du hdu allowed hallowed Ct sub hsub hsubC chamberDegree Xt X C maps
    grading hgr bT degT bX bZ par t A Φ hA hAinv hT hX hZ
  have hΨX : ∀ w p f, (∀ i, f i ∈ grading (w - (degT i : ℤ), p - par i)) →
      ∀ i, (Φ * Ring.inverse A) f (.inl i) ∈ grading (w - (degX i : ℤ), p - par (.inl i)) :=
    fun w p f hf i => by have h := hΨ w p f hf (.inl i); rwa [hdX] at h
  have hshift : ∀ (w : ℤ) c i, w - degB (.inr (c, i)) = w - (r : ℤ) - (degZ i : ℤ) := by
    intro w c i
    rw [hdZ]
    ring
  have hΨZ : ∀ w p f, (∀ i, f i ∈ grading (w - (degT i : ℤ), p - par i)) →
      ∀ c i, (Φ * Ring.inverse A) f (.inr (c, i)) ∈
        grading (w - (r : ℤ) - (degZ i : ℤ), p - par (.inr (c, i))) :=
    fun w p f hf c i => by have h := hΨ w p f hf (.inr (c, i)); rwa [hshift] at h
  have hone : parity 1 = 1 := parity_one_eq_one data coeffS hext parity hp
    fun β ν z k hne => hpar 0 1 (SetLike.GradedOne.one_mem) β ν z k hne
  have hsurj : Function.Surjective (Φ * Ring.inverse A) := by
    intro y
    refine ⟨(A * Ring.inverse Φ) y, ?_⟩
    rw [← Module.End.mul_apply, mul_assoc, ← mul_assoc (Ring.inverse A),
      Ring.inverse_mul_cancel A hA, one_mul, Ring.mul_inverse_cancel Φ hΦ, Module.End.one_apply]
  refine ⟨?_, isometry_of_comparison data coeffS hS hext energy hfin val hval hvadd e θ hθ E hE sgn hsgn
    wt hwt du hdu allowed hallowed Xt X C grading hgr bT degT bX degX bZ degZ par
    (Φ * Ring.inverse A) (LaurentFourierComparison maps (fun l => sub l.1) {l | allowed l}
      (fun l => wt l.1 + l.2 * du) θ) hcmp zNeg parity hz hp hbT hbX hbZ hΨX hΨZ
    ks hks term hterm hterm0 hpair⟩
  intro w f out hf hout vT vX vZ hvT hvX hvZ
  constructor
  · intro hrel
    exact eq_of_comparison data coeffS hS hext energy hfin val hval hvadd e θ hθ E hE sgn hsgn
      wt hwt du hdu allowed hallowed Xt X C grading hgr bT degT bX degX bZ degZ par
      (Φ * Ring.inverse A) (LaurentFourierComparison maps (fun l => sub l.1) {l | allowed l}
        (fun l => wt l.1 + l.2 * du) θ) hcmp zNeg parity hz hp hbT hbX hbZ hΨX hΨZ
      ks hks term hterm hterm0 hpair hone hsurj hliX hspX hliZ hspZ w f out hf
      (fun i => by obtain ⟨p, h⟩ := hout (.inl i); exact ⟨p, by rwa [hdX] at h⟩)
      (fun c i => by obtain ⟨p, h⟩ := hout (.inr (c, i)); exact ⟨p, by rwa [hshift] at h⟩)
      vT vX vZ hvT hvX hvZ hrel
  · rintro rfl
    exact hcmp w f hf vT vX vZ hvT hvX hvZ

end HodgeAtoms.BlowupCoefficientRings
