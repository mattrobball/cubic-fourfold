module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.kahler_linear_algebra.kahler_lefschetz_operator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.kahler_linear_algebra.kahler_dual_lefschetz
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.kahler_linear_algebra.kahler_lefschetz_contraction
import SymplecticGeometry.Analysis.Normed.Module.Alternating.Uncurry.Fin

@[expose] public section

open TauCeti ContinuousAlternatingMap
open scoped RealInnerProductSpace

namespace HodgeAtoms

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- On continuous alternating forms with values in a real normed space, `L` is left wedge by
`ω(u, w) = ⟪J u, w⟫`, and `Λ` is half the sum of insertions of `(b i, J (b i))` into the first
two slots. For orthogonal `J` and real dimension `2 n`, `L Λ - Λ L` acts on degree `k` by
`(k : ℝ) - n`. In degrees `0` and `1`, the identity reads `Λ L = n - k`. -/
@[blueprint "kahler_lefschetz_commutator"]
theorem kahlerLefschetz_commutator (J : AlmostComplexStructure V)
    (hJ : ∀ u w, ⟪J u, J w⟫ = ⟪u, w⟫) {n : ℕ} (hn : Module.finrank ℝ V = 2 * n)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) :
    (∀ α : V [⋀^Fin 0]→L[ℝ] F,
      kahlerDualLefschetz J b 0 (kahlerLefschetzOperator J 0 α) = (n : ℝ) • α) ∧
    (∀ α : V [⋀^Fin 1]→L[ℝ] F,
      kahlerDualLefschetz J b 1 (kahlerLefschetzOperator J 1 α) = ((n : ℝ) - 1) • α) ∧
    (∀ (p : ℕ) (α : V [⋀^Fin (p + 2)]→L[ℝ] F),
      kahlerLefschetzOperator J p (kahlerDualLefschetz J b p α) -
        kahlerDualLefschetz J b (p + 2) (kahlerLefschetzOperator J (p + 2) α) =
          ((p : ℝ) + 2 - n) • α) := by
  classical
  have hcard : (Fintype.card ι : ℝ) = 2 * n := by
    rw [← Module.finrank_eq_card_basis b.toBasis, hn]; push_cast; ring
  have hΛ : ∀ (q : ℕ) (β : V [⋀^Fin (q + 2)]→L[ℝ] F), kahlerDualLefschetz J b q β =
      (2⁻¹ : ℝ) • ∑ i, (β.curryLeft (b i)).curryLeft (J (b i)) := fun q β => rfl
  have hb : ∀ w, ∑ i, ⟪b i, w⟫ • b i = w := b.sum_repr'
  have hJb : ∀ w, ∑ i, ⟪J (b i), w⟫ • J (b i) = w := by
    intro w
    have h1 : ∀ i, ⟪J (b i), w⟫ • J (b i) = J.toLinearMap (-(⟪b i, J w⟫ • b i)) := by
      intro i
      rw [AlmostComplexStructure.inner_apply_left hJ, map_neg, map_smul, neg_smul]
    simp_rw [h1, ← _root_.map_sum, Finset.sum_neg_distrib, hb, map_neg]
    show -(J (J w)) = w
    rw [AlmostComplexStructure.apply_apply, neg_neg]
  have hone : ∀ i, ⟪J (b i), J (b i)⟫ = 1 := by
    intro i; rw [hJ, real_inner_self_eq_norm_sq, b.orthonormal.1 i]; norm_num
  have hJJ : ∀ i, innerSL ℝ (J (J (b i))) = -innerSL ℝ (b i) := by
    intro i; rw [AlmostComplexStructure.apply_apply, map_neg]
  have hnegsmul : ∀ {q : ℕ} (a : V →L[ℝ] ℝ) (γ : V [⋀^Fin q]→L[ℝ] F),
      alternatizeUncurryFin ((-a).smulRight γ) = -alternatizeUncurryFin (a.smulRight γ) := by
    intro q a γ
    have : (-a).smulRight γ = -(a.smulRight γ) := by ext; simp
    rw [this, ← neg_one_smul ℝ (a.smulRight γ), alternatizeUncurryFin_smul, neg_one_smul]
  refine ⟨?_, ?_, ?_⟩
  · intro α
    rw [show (kahlerDualLefschetz J b 0) = kahlerDualLefschetz (F := F) J b 0 from rfl, hΛ]
    have key : ∀ i, ((kahlerLefschetzOperator J 0 α).curryLeft (b i)).curryLeft (J (b i)) = α := by
      intro i
      rw [curryLeft_kahlerLefschetzOperator_zero J hJ, ContinuousAlternatingMap.curryLeft_alternatizeUncurryFin_smulRight_zero,
        innerSL_apply_apply, hone, one_smul]
    simp_rw [key, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hcard]
    congr 1; ring
  · intro α
    rw [hΛ]
    have key : ∀ i, ((kahlerLefschetzOperator J 1 α).curryLeft (b i)).curryLeft (J (b i)) =
        α - alternatizeUncurryFin ((innerSL ℝ (J (b i))).smulRight (α.curryLeft (J (b i)))) -
          alternatizeUncurryFin ((innerSL ℝ (b i)).smulRight (α.curryLeft (b i))) := by
      intro i
      rw [curryLeft_kahlerLefschetzOperator_succ J hJ (l := 0), curryLeft_add,
        _root_.add_apply,
        eq_sub_of_add_eq (ContinuousAlternatingMap.curryLeft_alternatizeUncurryFin_smulRight_add
          (innerSL ℝ (J (b i))) α (J (b i))),
        curryLeft_kahlerLefschetzOperator_zero J hJ, innerSL_apply_apply, hone, one_smul, hJJ,
        hnegsmul]
      abel
    simp_rw [key, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      sum_alternatizeUncurryFin_innerSL_smulRight_curryLeft (fun i => J (b i)) hJb,
      sum_alternatizeUncurryFin_innerSL_smulRight_curryLeft b hb, ← Nat.cast_smul_eq_nsmul ℝ, hcard]
    module
  · intro p α
    rw [hΛ, hΛ]
    have key : ∀ i, ((kahlerLefschetzOperator J (p + 1 + 1) α).curryLeft (b i)).curryLeft (J (b i)) =
        α - alternatizeUncurryFin ((innerSL ℝ (J (b i))).smulRight (α.curryLeft (J (b i)))) -
          alternatizeUncurryFin ((innerSL ℝ (b i)).smulRight (α.curryLeft (b i))) +
          kahlerLefschetzOperator J p ((α.curryLeft (b i)).curryLeft (J (b i))) := by
      intro i
      rw [curryLeft_kahlerLefschetzOperator_succ J hJ (l := p + 1), curryLeft_add,
        _root_.add_apply,
        eq_sub_of_add_eq (ContinuousAlternatingMap.curryLeft_alternatizeUncurryFin_smulRight_add
          (innerSL ℝ (J (b i))) α (J (b i))),
        curryLeft_kahlerLefschetzOperator_succ J hJ (l := p), innerSL_apply_apply, hone, one_smul, hJJ, hnegsmul]
      abel
    have key' : ∀ i, ((kahlerLefschetzOperator J (p + 2) α).curryLeft (b i)).curryLeft (J (b i)) =
        α - alternatizeUncurryFin ((innerSL ℝ (J (b i))).smulRight (α.curryLeft (J (b i)))) -
          alternatizeUncurryFin ((innerSL ℝ (b i)).smulRight (α.curryLeft (b i))) +
          kahlerLefschetzOperator J p ((α.curryLeft (b i)).curryLeft (J (b i))) := key
    simp_rw [key', Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ,
      sum_alternatizeUncurryFin_innerSL_smulRight_curryLeft (fun i => J (b i)) hJb (q := p + 1),
      sum_alternatizeUncurryFin_innerSL_smulRight_curryLeft b hb (q := p + 1),
      ← Nat.cast_smul_eq_nsmul ℝ, hcard, map_smul, _root_.map_sum]
    push_cast
    module

end HodgeAtoms
