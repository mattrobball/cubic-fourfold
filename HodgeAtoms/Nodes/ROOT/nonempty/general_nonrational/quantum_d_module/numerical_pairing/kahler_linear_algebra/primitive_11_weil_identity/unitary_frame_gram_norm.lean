module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Basic
public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow.Basic

public section

open TauCeti ContinuousAlternatingMap
open scoped RealInnerProductSpace

namespace HodgeAtoms

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Gram norm of a diagonal two-form.** In a unitary frame `e₁, …, eₙ, J e₁, …, J eₙ` of a real inner
product space of dimension `2 n`, the two-form `a = ∑ⱼ λⱼ eⱼ* ∧ (J eⱼ)*` has Gram norm
`|a|² = ∑ⱼ λⱼ²`. -/
@[blueprint "unitary_frame_gram_norm"]
theorem unitaryFrame_gramNorm (J : AlmostComplexStructure V) {n : ℕ}
    (hn : Module.finrank ℝ V = 2 * n)
    (e : Fin n → V) (he : Orthonormal ℝ (Sum.elim e (fun j => J (e j))))
    (lam : Fin n → ℝ) (a : V [⋀^Fin 2]→L[ℝ] ℝ)
    (ha : ∀ u w, a ![u, w] =
      ∑ j, lam j * (⟪e j, u⟫ * ⟪J (e j), w⟫ - ⟪e j, w⟫ * ⟪J (e j), u⟫)) :
    alternatingFormInner V 2 a a = ∑ j, lam j ^ 2 := by
  classical
  have hite := orthonormal_iff_ite.1 he
  have h1 (i j : Fin n) : ⟪e i, e j⟫ = if i = j then 1 else 0 := by
    simpa using hite (Sum.inl i) (Sum.inl j)
  have h2 (i j : Fin n) : ⟪J (e i), J (e j)⟫ = if i = j then 1 else 0 := by
    simpa using hite (Sum.inr i) (Sum.inr j)
  have h3 (i j : Fin n) : ⟪e i, J (e j)⟫ = 0 := by
    simpa using hite (Sum.inl i) (Sum.inr j)
  have h4 (i j : Fin n) : ⟪J (e i), e j⟫ = 0 := by
    simpa using hite (Sum.inr i) (Sum.inl j)
  set x : ⋀[ℝ]^2 V := ∑ j, lam j • exteriorPower.ιMulti ℝ 2 ![e j, J (e j)] with hx
  have hax : a = alternatingFormEquiv V 2 x := by
    ext v
    have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    rw [alternatingFormEquiv_apply, hv, ha]
    simp only [hx, sum_inner, real_inner_smul_left, exteriorPower.inner_ιMulti_two]
  rw [hax, alternatingFormInner_alternatingFormEquiv, hx]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    exteriorPower.inner_ιMulti_two,
    h1, h2, h3, h4]
  simp [pow_two]

end HodgeAtoms
