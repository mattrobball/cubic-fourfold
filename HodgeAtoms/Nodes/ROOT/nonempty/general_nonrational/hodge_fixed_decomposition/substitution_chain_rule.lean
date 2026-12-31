module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.substitution_chain_rule.algebraic_on_adjoin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.substitution_chain_rule.bulk_free_coordinates_dense
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution_public.bulkLinearSubstitution

public section

namespace HodgeAtoms

/-- Chain rule for a linear substitution of bulk coordinates: if `σ` is a bulk-free substitution
with images `b_(j β) ↦ ∑_α M β α • b_(j α)` (other `b_k` fixed), the `b_(j α)` are pairwise
distinct and `M` preserves their degrees, then `∂_(j α) (σ x) = ∑_β M β α • σ (∂_(j β) x)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.substitution_chain_rule"]
theorem bulkDerivative_linearSubstitution {T : Type} [Ring T] [Algebra ℂ T]
    [TopologicalSpace T] {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ}
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b) {L : ℕ}
    (j : Fin (L + 1) → {k : ℕ // 0 < k}) (hj : Function.Injective j)
    (M : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ)
    (hM : ∀ β α, M β α ≠ 0 → d (j β) = d (j α)) {σ : T →ₐ[ℂ] T}
    (hσ : IsBulkFreeSubstitution ops σ (bulkLinearSubstitution b j M)) (α : Fin (L + 1))
    (x : T) :
    ops.bulkDerivative (j α) (σ x) = ∑ β, M β α • σ (ops.bulkDerivative (j β) x) := by
  have hσ_cont : Continuous σ := hσ.1.1
  let U : Set T :=
    {y : T | (∀ k, ops.bulkDerivative k y = 0) ∧ ops.parity y = y} ∪ Set.range b
  let S : Subalgebra ℂ T := Algebra.adjoin ℂ U
  obtain ⟨hadd, hsmul, hT2, hdense⟩ := bulkFreeCoordinatesDense ops
  letI : ContinuousAdd T := hadd
  letI : ContinuousConstSMul ℂ T := hsmul
  letI : T2Space T := hT2
  have hgood := bulkDerivative_linearSubstitution_on_adjoin ops j hj M hM hσ α
  let f : T → T := fun y => ops.bulkDerivative (j α) (σ y)
  let g : T → T := fun y => ∑ β, M β α • σ (ops.bulkDerivative (j β) y)
  have hf : Continuous f := (ops.bulkDerivative_continuous (j α)).comp hσ_cont
  have hg : Continuous g := by
    dsimp [g]
    apply continuous_finsetSum
    intro β hβ
    exact (hσ_cont.comp (ops.bulkDerivative_continuous (j β))).const_smul (M β α)
  have hEqOn : Set.EqOn f g (S : Set T) := by
    intro y hy
    exact (hgood y hy).2
  have hEq : f = g := Continuous.ext_on hdense hf hg hEqOn
  simpa [f, g] using congrFun hEq x

end HodgeAtoms
