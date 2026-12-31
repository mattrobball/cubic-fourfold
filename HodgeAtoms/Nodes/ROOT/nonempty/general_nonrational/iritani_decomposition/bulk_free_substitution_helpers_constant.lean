module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_laurent_product_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_cone_bulk_coefficient_canonical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_ext.coefficient_separation_abstract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_ext.level_lift_sum_rep
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom
import Mathlib.Topology.Order.Basic

public section

open scoped TensorProduct DirectSum Classical

namespace HodgeAtoms

open BlowupCoefficientRings

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])
local notation "BulkPoly[" R ", " d "]" =>
  (MvPolynomial EvenIdx[d] R ⊗[R] ExteriorAlgebra R (OddIdx[d] →₀ R))

section Abstract

variable {R : Type} [CommRing R] {P : Type} [Ring P] [Algebra R P]
  {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
  {alg : ∀ a : R, algebraMap R P a ∈ G 0}
  {mul : ∀ u v (x : G u) (y : G v), (x : P) * y ∈ G (u + v)}

/-- One polynomial computes all level lifts of `x` up to a given level. -/
private theorem exists_common_representative (q : QuotientComponentProductData G K J alg mul)
    (x : degreewiseBulkCoordinateCompletion q) (m : ℕ) :
    ∃ p : P, ∀ n ≤ m, ∀ {N : Type} [AddCommGroup N] [Module R N] (f : P →ₗ[R] N)
      (hf : ∀ y ∈ J n, f y = 0), degreewiseCompletionLevelLift q n f hf x = f p := by
  choose r hr using fun w => degreewiseCompletion_exists_rep q m w (degreewiseCompletionComponent q x w)
  exact ⟨_, fun n hn N _ _ f hf => degreewiseCompletionLevelLift_eq_sum_rep q x r hr hn f hf⟩

/-- A set which contains, for every level, an element agreeing with `x` at that level in all
degrees, has `x` in its closure. -/
private theorem mem_closure_of_forall_limπ (q : QuotientComponentProductData G K J alg mul)
    (V : Set (degreewiseBulkCoordinateCompletion q)) (x : degreewiseBulkCoordinateCompletion q)
    (h : ∀ n : ℕ, ∃ y ∈ V, ∀ w, (q.quotientTower w).limπ n (degreewiseCompletionComponent q y w) =
      (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w)) :
    x ∈ @closure _ (degreewiseCompletionTopology q) V := by
  let _ : TopologicalSpace (degreewiseBulkCoordinateCompletion q) := degreewiseCompletionTopology q
  choose y hyV hy using h
  have hstep : ∀ (w : ℤ) (n : ℕ) (s t : (q.quotientTower w).lim),
      (q.quotientTower w).limπ (n + 1) s = (q.quotientTower w).limπ (n + 1) t →
        (q.quotientTower w).limπ n s = (q.quotientTower w).limπ n t := by
    intro w n s t hst
    have h1 := LinearMap.congr_fun ((q.quotientTower w).transition_comp_limπ n) s
    have h2 := LinearMap.congr_fun ((q.quotientTower w).transition_comp_limπ n) t
    exact h1.symm.trans ((congrArg ((q.quotientTower w).transition n) hst).trans h2)
  have hdown : ∀ (w : ℤ) (s t : (q.quotientTower w).lim) (n k : ℕ),
      (q.quotientTower w).limπ (n + k) s = (q.quotientTower w).limπ (n + k) t →
        (q.quotientTower w).limπ n s = (q.quotientTower w).limπ n t := by
    intro w s t n k
    induction k with
    | zero => exact fun hst => hst
    | succ k ih => exact fun hst => ih (hstep w (n + k) s t hst)
  have hmono : ∀ n m, n ≤ m → ∀ w,
      (q.quotientTower w).limπ n (degreewiseCompletionComponent q (y m) w) =
        (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w) := by
    intro n m hnm w
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    exact hdown w _ _ n k (hy (n + k) w)
  refine mem_closure_of_tendsto (f := y) (b := Filter.atTop) ?_ (Filter.Eventually.of_forall hyV)
  have hnhds : nhds x = @nhds _ (degreewiseCompletionTopology q) x := rfl
  rw [hnhds, degreewiseCompletionTopology_eq_iInf q, nhds_iInf, Filter.tendsto_iInf]
  intro n
  let _ : TopologicalSpace (∀ w : ℤ, (q.quotientTower w).obj (Opposite.op n)) := ⊥
  rw [nhds_induced, Filter.tendsto_comap_iff]
  refine (tendsto_const_nhds (x := fun w =>
    (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w))).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop n] with m hm
  exact (funext (hmono n m hm)).symm

end Abstract

variable {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
  {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}

/-- The part of a cone-and-bulk polynomial which is constant in the bulk variables has the same
coefficients at the constant bulk monomial and no others. -/
private theorem exists_constantBulkPart (p : (S ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkPoly[R, d]) :
    ∃ u : S ⊗[R] AddMonoidAlgebra R M, ∀ (c : M) (mb : BulkIndex[d]),
      coneTensorCoefficient (R := R) (S := S) (M := M) d c mb (u ⊗ₜ[R] 1) =
        if mb = (0, ∅) then coneTensorCoefficient (R := R) (S := S) (M := M) d c (0, ∅) p
        else 0 := by
  have hone : (1 : BulkPoly[R, d]) = ((MvPolynomial.basisMonomials EvenIdx[d] R).tensorProduct
      (Finsupp.basisSingleOne (R := R) (ι := OddIdx[d])).ExteriorAlgebra) (0, ∅) := by
    rw [Module.Basis.tensorProduct_apply, MvPolynomial.coe_basisMonomials,
      show (Finsupp.basisSingleOne (R := R) (ι := OddIdx[d])).ExteriorAlgebra ∅ = 1 from
        (ExteriorAlgebra.basis_apply _ _).trans (ExteriorAlgebra.ιMulti_zero_apply _)]
    rfl
  induction p using TensorProduct.inductionOn with
  | add p₁ p₂ h₁ h₂ =>
    obtain ⟨u₁, h₁⟩ := h₁
    obtain ⟨u₂, h₂⟩ := h₂
    refine ⟨u₁ + u₂, fun c mb => ?_⟩
    rw [TensorProduct.add_tmul, map_add, h₁, h₂, map_add]
    split_ifs
    · rfl
    · exact add_zero 0
  | tmul u b =>
    refine ⟨((MvPolynomial.basisMonomials EvenIdx[d] R).tensorProduct
      (Finsupp.basisSingleOne (R := R) (ι := OddIdx[d])).ExteriorAlgebra).repr b (0, ∅) • u,
      fun c mb => ?_⟩
    rw [← TensorProduct.smul_tmul', map_smul]
    induction u using TensorProduct.inductionOn with
    | add u₁ u₂ h₁ h₂ =>
      rw [TensorProduct.add_tmul, map_add, smul_add, h₁, h₂, TensorProduct.add_tmul, map_add]
      split_ifs
      · rfl
      · exact add_zero 0
    | tmul s m =>
      rw [coneTensorCoefficient_tmul, coneTensorCoefficient_tmul, hone, Module.Basis.repr_self,
        Finsupp.single_apply]
      by_cases hmb : mb = (0, ∅)
      · subst hmb
        rw [ite_eq_left rfl, ite_eq_left rfl, one_smul]
      · rw [ite_eq_right (Ne.symm hmb), ite_eq_right hmb, zero_smul, smul_zero]

/-- An element of a cone-and-bulk completion whose coefficients at all nonconstant bulk monomials
vanish is a limit of polynomials which are constant in the bulk variables. -/
theorem mem_closure_range_of_coneBulkCoefficient_eq_zero
    (data : ConeBulkCompletionData R S GS M degM wt d)
    (x : degreewiseBulkCoordinateCompletion data.quotData)
    (hx : ∀ (c : M) (mb : BulkIndex[d]), mb ≠ (0, ∅) → coneBulkCoefficient data c mb x = 0) :
    x ∈ @closure _ (degreewiseCompletionTopology data.quotData)
      (Set.range fun u : S ⊗[R] AddMonoidAlgebra R M =>
        degreewiseCompletionCanonicalMap data.quotData (u ⊗ₜ[R] (1 : BulkPoly[R, d]))) := by
  refine mem_closure_of_forall_limπ data.quotData _ x fun n => ?_
  obtain ⟨p, hp⟩ := exists_common_representative data.quotData x (n + 2)
  obtain ⟨u, hu⟩ := exists_constantBulkPart (R := R) (S := S) (M := M) (d := d) p
  refine ⟨_, ⟨u, rfl⟩, fun w => ?_⟩
  have htest : ∀ a : (S ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkPoly[R, d],
      (∀ i : M × BulkIndex[d], coneBulkCoefficientLevel wt i.1 i.2 ≤ n + 2 →
        coneTensorCoefficient (R := R) (S := S) (M := M) d i.1 i.2 a = 0) → a ∈ data.J n :=
    fun a h => mem_level_of_coneTensorCoefficient_eq_zero data n a
      (fun q mb hwt hb => h (q, mb)
        (coneBulkCoefficientLevel_le_of_surviving (wt := wt) (d := d) q mb n hwt hb))
  have hzero := degreewiseCompletion_limπ_eq_zero_of_levelLift_eq_zero data.quotData
    (I := M × BulkIndex[d]) (L := fun i => coneBulkCoefficientLevel wt i.1 i.2) (N := S)
    (fun i => coneTensorCoefficient (R := R) (S := S) (M := M) d i.1 i.2)
    (fun i => coneTensorCoefficient_eq_zero_of_mem data i.1 i.2) n htest
    (degreewiseCompletionCanonicalMap data.quotData (u ⊗ₜ[R] (1 : BulkPoly[R, d])) - x) ?_ w
  · have hadd : ∀ a b : degreewiseBulkCoordinateCompletion data.quotData,
        degreewiseCompletionComponent data.quotData (a + b) w =
          degreewiseCompletionComponent data.quotData a w +
            degreewiseCompletionComponent data.quotData b w := by
      intro a b
      rw [degreewiseCompletionComponent_eq_apply, degreewiseCompletionComponent_eq_apply,
        degreewiseCompletionComponent_eq_apply]
      exact DFinsupp.add_apply _ _ w
    have h := hadd (degreewiseCompletionCanonicalMap data.quotData
      (u ⊗ₜ[R] (1 : BulkPoly[R, d])) - x) x
    rw [sub_add_cancel] at h
    refine (congrArg _ h).trans ?_
    rw [map_add, hzero, zero_add]
  · rintro ⟨c, mb⟩ hlevel
    rw [map_sub, sub_eq_zero]
    refine (coneBulkCoefficient_eq_levelLift data c mb _).symm.trans ?_
    rw [finiteConeBulkCoefficientCanonical, hu]
    by_cases hmb : mb = (0, ∅)
    · subst hmb
      rw [ite_eq_left rfl]
      exact (hp _ hlevel _ (coneTensorCoefficient_eq_zero_of_mem data c (0, ∅))).symm
    · rw [ite_eq_right hmb, ← hx c mb hmb]
      exact coneBulkCoefficient_eq_levelLift data c mb x

end HodgeAtoms
