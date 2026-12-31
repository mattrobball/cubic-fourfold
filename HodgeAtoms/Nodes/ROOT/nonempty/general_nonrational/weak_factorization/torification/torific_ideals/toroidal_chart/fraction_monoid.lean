module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Extending a character of a monoid to a monoid of fractions

A multiplicative family of elements of an integrally closed domain, indexed by a monoid `E`, extends
to the monoid `P` of fractions with denominators `m₀` as soon as some positive multiple of every
element of `P` corresponds to an element of the domain.
-/

public section

namespace HodgeAtoms

variable {M C : Type*} [AddCommGroup M] [CommRing C] [IsDomain C]

/-- Two fractions with denominators powers of `f m₀` for the same exponent agree. -/
private theorem fraction_eq (E : AddSubmonoid M) (f : E → C) (hadd : ∀ x y, f (x + y) = f x * f y)
    {m₀ : M} (hm₀ : m₀ ∈ E) (hf : f ⟨m₀, hm₀⟩ ≠ 0) (hpow : ∀ k : ℕ, f ⟨k • m₀, nsmul_mem hm₀ k⟩ =
      f ⟨m₀, hm₀⟩ ^ k) {x : M} {k l : ℕ} (hk : x + k • m₀ ∈ E) (hl : x + l • m₀ ∈ E) {c : C}
    (hc : c * f ⟨m₀, hm₀⟩ ^ k = f ⟨_, hk⟩) : c * f ⟨m₀, hm₀⟩ ^ l = f ⟨_, hl⟩ := by
  refine mul_right_cancel₀ (pow_ne_zero k hf) ?_
  have h1 : f ⟨_, hk⟩ * f ⟨m₀, hm₀⟩ ^ l = f ⟨_, hl⟩ * f ⟨m₀, hm₀⟩ ^ k := by
    rw [← hpow, ← hpow, ← hadd, ← hadd]
    exact congrArg f (Subtype.ext (add_right_comm x (k • m₀) (l • m₀)))
  rw [← h1, ← hc]
  ring

/-- Let `E ≤ P` be monoids in an abelian group, `m₀` in `E` such that every element of `P` lies in
`E` after adding a multiple of `m₀`, and `f` a multiplicative map from `E` to an integrally closed
domain `C` with `f(m₀) ≠ 0`. If for every `x` in `P` some positive multiple `l x` is sent to an
element of `C` by the extension of `f` to fractions, then `f` extends to a multiplicative map from
`P` to `C`. -/
theorem exists_monoidHom_of_fraction [IsIntegrallyClosed C] (E P : AddSubmonoid M) (hEP : E ≤ P)
    (f : Multiplicative E →* C) {m₀ : M} (hm₀ : m₀ ∈ E)
    (hf : f (Multiplicative.ofAdd ⟨m₀, hm₀⟩) ≠ 0) (hk : ∀ x ∈ P, ∃ k : ℕ, x + k • m₀ ∈ E)
    (hP : ∀ x ∈ P, ∃ l : ℕ, 0 < l ∧ ∃ (c : C) (k : ℕ) (h : l • x + k • m₀ ∈ E),
      c * f (Multiplicative.ofAdd ⟨m₀, hm₀⟩) ^ k = f (Multiplicative.ofAdd ⟨_, h⟩)) :
    ∃ g : Multiplicative P →* C,
      (∀ x : E, g (Multiplicative.ofAdd ⟨x, hEP x.2⟩) = f (Multiplicative.ofAdd x)) ∧
      ∀ (x : P) (k : ℕ) (h : (x : M) + k • m₀ ∈ E),
        g (Multiplicative.ofAdd x) * f (Multiplicative.ofAdd ⟨m₀, hm₀⟩) ^ k =
          f (Multiplicative.ofAdd ⟨_, h⟩) := by
  let f' : E → C := fun x => f (Multiplicative.ofAdd x)
  have hadd : ∀ x y, f' (x + y) = f' x * f' y := fun x y => by
    simp only [f', ofAdd_add, map_mul]
  have hpow : ∀ k : ℕ, f' ⟨k • m₀, nsmul_mem hm₀ k⟩ = f' ⟨m₀, hm₀⟩ ^ k := fun k => by
    have h1 : (⟨k • m₀, nsmul_mem hm₀ k⟩ : E) = k • ⟨m₀, hm₀⟩ := rfl
    simp only [f', h1, ofAdd_nsmul, map_pow]
  have hpow' : ∀ (k : ℕ) (x : E), f' (k • x) = f' x ^ k := fun k x => by
    simp only [f', ofAdd_nsmul, map_pow]
  let d := f' ⟨m₀, hm₀⟩
  have hd : d ≠ 0 := hf
  have hex : ∀ x : P, ∃ c : C, ∀ (k : ℕ) (h : (x : M) + k • m₀ ∈ E), c * d ^ k = f' ⟨_, h⟩ := by
    intro x
    obtain ⟨k, hkx⟩ := hk x x.2
    obtain ⟨l, hl, c, k', hx, hc⟩ := hP x x.2
    let F := FractionRing C
    have hinj : Function.Injective (algebraMap C F) := IsFractionRing.injective C F
    have hdF : algebraMap C F d ≠ 0 := fun h => hd (hinj (h.trans (map_zero _).symm))
    let v : F := algebraMap C F (f' ⟨_, hkx⟩) / algebraMap C F d ^ k
    have hlk : l • (x : M) + (l * k) • m₀ ∈ E := by
      have := nsmul_mem hkx l
      rwa [smul_add, ← mul_smul] at this
    have h1 : f' ⟨_, hkx⟩ ^ l = c * d ^ (l * k) := by
      rw [fraction_eq E f' hadd hm₀ hf hpow hx hlk hc, ← hpow']
      exact congrArg f' (Subtype.ext (by
        change l • ((x : M) + k • m₀) = _
        rw [smul_add, ← mul_smul]))
    have hv : v ^ l = algebraMap C F c := by
      rw [div_pow, ← map_pow, h1, map_mul, map_pow, ← pow_mul, mul_comm k l,
        mul_div_cancel_right₀ _ (pow_ne_zero _ hdF)]
    obtain ⟨c', hc'⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := C) hl
      (hv ▸ isIntegral_algebraMap : IsIntegral C (v ^ l))
    have h2 : c' * d ^ k = f' ⟨_, hkx⟩ := by
      apply hinj
      rw [map_mul, hc', map_pow, div_mul_cancel₀ _ (pow_ne_zero _ hdF)]
    exact ⟨c', fun k₁ h₁ => fraction_eq E f' hadd hm₀ hf hpow hkx h₁ h2⟩
  choose g hg using hex
  have huniq : ∀ (x : P) (c : C) (k : ℕ) (h : (x : M) + k • m₀ ∈ E), c * d ^ k = f' ⟨_, h⟩ →
      g x = c := fun x c k h hc =>
    mul_right_cancel₀ (pow_ne_zero k hd) ((hg x k h).trans hc.symm)
  have hgE : ∀ x : E, g ⟨x, hEP x.2⟩ = f' x := fun x =>
    huniq _ _ 0 (by rw [zero_smul, add_zero]; exact x.2) (by
      rw [pow_zero, mul_one]
      exact congrArg f' (Subtype.ext
        ((congrArg ((x : M) + ·) (zero_nsmul m₀)).trans (add_zero _)).symm))
  refine ⟨{ toFun := fun x => g x.toAdd, map_one' := ?_, map_mul' := fun x y => ?_ },
    fun x => hgE x, fun x k h => hg x k h⟩
  · exact (hgE 0).trans (map_one f)
  · obtain ⟨k, hx⟩ := hk _ x.toAdd.2
    obtain ⟨l, hy⟩ := hk _ y.toAdd.2
    have h1 : ((x.toAdd + y.toAdd : P) : M) + (k + l) • m₀ =
        ((x.toAdd : M) + k • m₀) + ((y.toAdd : M) + l • m₀) := by
      rw [AddSubmonoid.coe_add, add_smul]
      abel
    refine huniq (x.toAdd + y.toAdd) _ (k + l) (h1 ▸ add_mem hx hy) ?_
    calc g x.toAdd * g y.toAdd * d ^ (k + l) = g x.toAdd * d ^ k * (g y.toAdd * d ^ l) := by ring
      _ = f' (⟨_, hx⟩ + ⟨_, hy⟩) := by rw [hg _ k hx, hg _ l hy, hadd]
      _ = _ := congrArg f' (Subtype.ext h1.symm)

end HodgeAtoms
