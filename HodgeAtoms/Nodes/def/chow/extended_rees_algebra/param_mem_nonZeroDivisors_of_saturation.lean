module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.extended_rees_algebra
public import Mathlib.RingTheory.Ideal.Colon

/-!
# The parameter is regular on the saturated quotient

For an ideal `q` of a commutative ring `R`, working in the extended Rees algebra
`B = R[t, J t⁻¹]` of an ideal `J` (project convention: `t` is the parameter with special
fibre `t = 0`), let `qB` be the extension of `q` to `B` and let `qB : t^∞ := ⨆ i, qB.colon {t^i}`
be its `t`-saturation. If `z ∈ B` satisfies `t * z ∈ qB : t^∞`, then `z ∈ qB : t^∞`; that is,
the parameter `t` is a nonzerodivisor on `B ⧸ qB : t^∞`.

This is the algebraic core of the flatness of the strict transform: on each Rees chart of a
deformation to the normal cone, the closure of the inverse image of a closed subscheme over it is
`Spec (B ⧸ qB : t^∞)`, and flatness over the affine line is nonzerodivisor-regularity of the
parameter. The saturation is needed: the bare extension `qB` can have `t` a zerodivisor (for the
chart `W = V(x) ⊂ 𝔸²`, `I = pt`, the inverse image of the origin is `V(y, u·s)`, whose
`s = 0` part is a whole extra line).
-/

public section

open LaurentPolynomial

namespace HodgeAtoms

universe u

variable {R : Type u} [CommRing R]

/-- The parameter `t` of the extended Rees algebra, as an element of the algebra (the image of
the Laurent monomial `T 1`). -/
noncomputable def extendedReesAlgebra.param (J : Ideal R) : extendedReesAlgebra J :=
  ⟨LaurentPolynomial.T 1, fun m => by
    rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · subst h; simp
    · exact Ideal.zero_mem _⟩

/-- The parameter `t` of the extended Rees algebra, as a Laurent monomial: it is the image
of `T 1`. Unfolding equation for `extendedReesAlgebra.param`. -/
theorem extendedReesAlgebra.param_coe (J : Ideal R) :
    ((extendedReesAlgebra.param J : extendedReesAlgebra J) : LaurentPolynomial R) =
      LaurentPolynomial.T 1 := by
  rfl

theorem extendedReesAlgebra.param_mem_of_param_mul_mem_saturation (J q : Ideal R)
    (z : extendedReesAlgebra J)
    (hz : extendedReesAlgebra.param J * z ∈
      ⨆ i : ℕ, (Ideal.map (algebraMap R (extendedReesAlgebra J)) q).colon
        {extendedReesAlgebra.param J ^ i}) :
    z ∈ ⨆ i : ℕ, (Ideal.map (algebraMap R (extendedReesAlgebra J)) q).colon
      {extendedReesAlgebra.param J ^ i} := by
  classical
  let B := extendedReesAlgebra J
  let t := extendedReesAlgebra.param J
  let qB := Ideal.map (algebraMap R B) q
  have hMono : Monotone fun i => qB.colon {t ^ i} := by
    intro i j hij z hz
    rw [Submodule.mem_colon_singleton, smul_eq_mul] at hz ⊢
    obtain ⟨k, rfl⟩ : ∃ k, j = i + k := ⟨j - i, (Nat.add_sub_cancel' hij).symm⟩
    rw [show z * t ^ (i + k) = t ^ k * (z * t ^ i) by rw [pow_add]; ring]
    have h := Submodule.smul_mem qB (t ^ k) hz
    rwa [smul_eq_mul] at h
  have hDir : Directed (· ≤ ·) fun i => qB.colon {t ^ i} :=
    fun i j => ⟨max i j, hMono (le_max_left _ _), hMono (le_max_right _ _)⟩
  clear hMono
  obtain ⟨i, hi⟩ := (Submodule.mem_iSup_of_directed _ hDir).mp hz
  rw [Submodule.mem_colon_singleton, smul_eq_mul] at hi
  refine le_iSup (fun i => qB.colon {t ^ i}) (i + 1) ?_
  rw [Submodule.mem_colon_singleton, smul_eq_mul,
    show z * t ^ (i + 1) = t * z * t ^ i by rw [pow_succ]; ring]
  exact hi

end HodgeAtoms
