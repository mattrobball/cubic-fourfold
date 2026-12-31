module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_grading_public.polyBasis
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration_public.polyVar
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration_public.polyMonomial
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.ordinary_j_stage_finite
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.stageLambda
import all HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.stageLambda
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration_private.helpers_1
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_stage_coordinate
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic

public section
open scoped Classical
namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J] (w : J → ℤ)

/-- Multiplication by an inverse lambda monomial shifts precisely one
index, with no sign or change of the bulk word. -/
theorem polyBasis_repr_lambda (f : Poly Γ w) (e L : ℕ) (d : Γ)
    (a : {u // Even (w u)} →₀ ℕ) (s : Finset ({u // Odd (w u)})) :
    (polyBasis Γ w).repr (polyMonomial Γ w e 0 * f) ((L,d),(a,s)) =
      if e ≤ L then (polyBasis Γ w).repr f ((L-e,d),(a,s)) else 0 := by
  let B := polyBasis Γ w
  let A := (B.coord ((L,d),(a,s))).comp (Algebra.lmul ℂ (Poly Γ w) (polyMonomial Γ w e 0))
  let C : Poly Γ w →ₗ[ℂ] ℂ := if e ≤ L then B.coord ((L-e,d),(a,s)) else 0
  have eq : A = C := by
    apply B.ext
    rintro ⟨⟨k,c⟩,v⟩
    have he : polyMonomial Γ w e 0 * B ((k,c),v) = B ((e+k,c),v) := by
      dsimp only [B]
      rw [polyBasis_eq_prod, polyBasis_eq_prod, ← mul_assoc, polyMonomial_mul, zero_add]
      rfl
    change B.repr (polyMonomial Γ w e 0 * B ((k,c),v)) ((L,d),(a,s)) = _
    rw [he, B.repr_self]
    dsimp only [C]
    split
    · change _ = B.repr _ _
      rw [B.repr_self, Finsupp.single_apply, Finsupp.single_apply]
      simp only [Prod.mk.injEq, show e + k = L ↔ k = L - e by omega]
    · rw [Finsupp.single_apply, ite_eq_right (by intro h; have := congrArg Prod.fst (congrArg Prod.fst h); dsimp at this; omega)]
      rfl
  change A f = _
  rw [eq]
  dsimp only [C]
  split <;> rfl

/-- At all sufficiently high stages the first L+1 inverse lambda coordinates
of a fixed curve and bulk monomial are linear and equivariant for shifts. -/
theorem exists_stageLambda_coordinates [Fintype J] (ω : Γ → ℝ) (pos : J → ℕ)
    (hω : ∀ d e, ω (d + e) = ω d + ω e) (hω0 : ∀ d, 0 ≤ ω d)
    (d : Γ) (a : {u // Even (w u)} →₀ ℕ) (s : Finset ({u // Odd (w u)})) (L : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ A : ℕ → Stage ω w pos n →ₗ[ℂ] ℂ,
      (∀ k ≤ L, ∀ f, A k (Ideal.Quotient.mk (filtration ω w pos n) f) =
        (polyBasis Γ w).repr f ((k,d),(a,s))) ∧
      ∀ k ≤ L, ∀ e x, A k (stageLambda ω w pos n e * x) =
        if e ≤ k then A (k-e) x else 0 := by
  choose N hN using fun k => polyBasis_repr_eq_of_eventually_mk_eq ω w pos hω hω0 ((k,d),(a,s))
  refine ⟨(Finset.range (L+1)).sup N, fun n hn => ?_⟩
  let q := Ideal.Quotient.mkₐ ℂ (filtration ω w pos n)
  choose rep hr using fun x : Stage ω w pos n => Ideal.Quotient.mkₐ_surjective ℂ _ x
  have ex (k : ℕ) : ∃ B : Stage ω w pos n →ₗ[ℂ] ℂ, k ≤ L → ∀ f,
      B (q f) = (polyBasis Γ w).repr f ((k,d),(a,s)) := by
    by_cases hk : k ≤ L
    · have hkn : N k ≤ n := (Finset.le_sup (f := N) (Finset.mem_range.mpr (by omega : k < L+1))).trans hn
      have hc (x : Stage ω w pos n) (f : Poly Γ w) (hf : q f = x) :
          (polyBasis Γ w).repr (rep x) ((k,d),(a,s)) = (polyBasis Γ w).repr f ((k,d),(a,s)) :=
        hN k n hkn _ _ ((hr x).trans hf.symm)
      refine ⟨{ toFun := fun x => (polyBasis Γ w).repr (rep x) ((k,d),(a,s))
                map_add' := ?_
                map_smul' := ?_ }, fun _ f => hc _ _ rfl⟩
      · intro x y
        rw [hc (x+y) (rep x + rep y) (by rw [map_add]; exact congrArg₂ (· + ·) (hr x) (hr y)),
          map_add, Finsupp.add_apply]
      · intro c x
        rw [hc (c • x) (c • rep x) (by rw [map_smul]; exact congrArg (c • ·) (hr x)),
          map_smul, Finsupp.smul_apply]; rfl
    · exact ⟨0,fun h => (hk h).elim⟩
  choose A hA using ex
  refine ⟨A,hA,?_⟩
  intro k hk e x
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (filtration ω w pos n) x
  change A k (q (polyMonomial Γ w e 0) * q f) = if e ≤ k then A (k-e) (q f) else 0
  rw [← map_mul, hA k hk, hA (k-e) (by omega), polyBasis_repr_lambda]

end HodgeAtoms.QRR
