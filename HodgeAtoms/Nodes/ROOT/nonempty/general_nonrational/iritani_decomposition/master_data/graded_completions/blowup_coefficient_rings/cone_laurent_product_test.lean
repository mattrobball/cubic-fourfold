module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Ring.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_laurent_product_test.homogeneous_vanishing

public section

open scoped TensorProduct

namespace HodgeAtoms.BlowupCoefficientRings

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])
local notation "BulkPoly[" R ", " d "]" =>
  (MvPolynomial EvenIdx[d] R ⊗[R] ExteriorAlgebra R (OddIdx[d] →₀ R))
local notation "ConePoly[" R ", " S ", " M ", " d "]" =>
  ((S ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkPoly[R, d])


/-- Survival of a cone-and-bulk index at level `N`. -/
private def Survives {M : Type} [AddCommMonoid M] (wt : M →+ ℝ) (d : {a : ℕ // 0 < a} → ℕ)
    (N : ℕ) (q : M) (mb : BulkIndex[d]) : Prop :=
  wt q < ((N + 1 : ℕ) : ℝ) ∧ ((∀ a : EvenIdx[d], (a.1.1 ≤ N + 1 → mb.1 a < N + 1) ∧
        (N + 1 < a.1.1 → mb.1 a = 0)) ∧
      (∀ a ∈ mb.2, a.1.1 ≤ N + 1 ∧ 0 < N))

/-- Elements of the level-`N` ideal have zero coefficient at every surviving index. -/
private theorem coef_eq_zero_of_mem
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {d : {a : ℕ // 0 < a} → ℕ}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ}
    (tgt : ConeBulkCompletionData R S GS M degM wt d) (N : ℕ)
    (x : ConePoly[R, S, M, d]) (hx : x ∈ tgt.J N) (q : M) (mb : BulkIndex[d])
    (hs : Survives wt d N q mb) :
    coneTensorCoefficient (S := S) d q mb x = 0 := by
  have hx' : x ∈ (tgt.J N).restrictScalars R := hx
  rw [tgt.J_eq N] at hx'
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ h₁ h₂ => by rw [map_add, h₁, h₂, add_zero])
    (fun r _ _ h => by rw [map_smul, h, smul_zero]) hx'
  rintro _ ⟨s, m, b, rfl, hm | hB⟩
  · have hm0 : m.coeff q = 0 := by
      by_contra hn
      exact (not_le_of_gt hs.1) (AddMonoidAlgebra.mem_supported.mp hm
        (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hn)))
    rw [coneTensorCoefficient_tmul, hm0, zero_smul, smul_zero]
  · have hb0 := ((superPolyBulkFiltration R d).2.2.2.2.2.2.2.2 N b).mp hB mb hs.2
    rw [coneTensorCoefficient_tmul, hb0, zero_smul]

/-- Left multiplication by a scalar `(c ⊗ 1) ⊗ 1` scales every coefficient by `c`. -/
private theorem coef_scalar_mul
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S]
    {d : {a : ℕ // 0 < a} → ℕ} {M : Type} [AddCommMonoid M]
    (q : M) (mb : BulkIndex[d]) (c : S) (z : ConePoly[R, S, M, d]) :
    coneTensorCoefficient (S := S) d q mb
        (((c ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] (1 : BulkPoly[R, d])) * z) =
      c * coneTensorCoefficient (S := S) d q mb z := by
  letI : NonUnitalNonAssocSemiring ConePoly[R, S, M, d] := inferInstance
  have key : ((c ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] (1 : BulkPoly[R, d])) * z =
      TensorProduct.map (TensorProduct.map (LinearMap.mulLeft R c) LinearMap.id)
        LinearMap.id z := by
    induction z using TensorProduct.induction_on with
    | zero => rw [mul_zero, map_zero]
    | add x y hx hy => rw [mul_add, hx, hy, map_add]
    | tmul y b =>
      induction y using TensorProduct.induction_on with
      | zero => rw [TensorProduct.zero_tmul, mul_zero, map_zero]
      | add y z hy hz =>
        rw [TensorProduct.add_tmul, mul_add, hy, hz, map_add]
      | tmul s m =>
        simp [Algebra.TensorProduct.tmul_mul_tmul]
  rw [key, coneTensorCoefficient_map]
  rfl


/-- The monomial basis of the bulk polynomial algebra. -/
private noncomputable abbrev bas (R : Type) [CommRing R] (d : {a : ℕ // 0 < a} → ℕ) :
    Module.Basis BulkIndex[d] R BulkPoly[R, d] :=
  (MvPolynomial.basisMonomials EvenIdx[d] R).tensorProduct
    (Finsupp.basisSingleOne (R := R) (ι := OddIdx[d])).ExteriorAlgebra

/-- `x` agrees modulo the level-`N` ideal with the finite sum of its surviving monomial terms
over `T`, and its coefficients at surviving indices off `T` vanish. -/
private def Expands
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {d : {a : ℕ // 0 < a} → ℕ}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ}
    (tgt : ConeBulkCompletionData R S GS M degM wt d) (N : ℕ)
    (x : ConePoly[R, S, M, d]) : Prop :=
  ∃ T : Finset (M × BulkIndex[d]),
    (∀ α ∈ T, Survives wt d N α.1 α.2) ∧
    (∀ α : M × BulkIndex[d], Survives wt d N α.1 α.2 → α ∉ T →
      coneTensorCoefficient (S := S) d α.1 α.2 x = 0) ∧
    x - ∑ α ∈ T, (coneTensorCoefficient (S := S) d α.1 α.2 x ⊗ₜ[R]
        AddMonoidAlgebra.single α.1 (1 : R)) ⊗ₜ[R] bas R d α.2 ∈ tgt.J N

private theorem expands_add
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {d : {a : ℕ // 0 < a} → ℕ}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ}
    (tgt : ConeBulkCompletionData R S GS M degM wt d) (N : ℕ)
    (x y : ConePoly[R, S, M, d]) (hx : Expands tgt N x) (hy : Expands tgt N y) :
    Expands tgt N (x + y) := by
  classical
  obtain ⟨T₁, hT₁, h0₁, hm₁⟩ := hx
  obtain ⟨T₂, hT₂, h0₂, hm₂⟩ := hy
  let f : ConePoly[R, S, M, d] → M × BulkIndex[d] → ConePoly[R, S, M, d] := fun z α =>
    (coneTensorCoefficient (S := S) d α.1 α.2 z ⊗ₜ[R]
        AddMonoidAlgebra.single α.1 (1 : R)) ⊗ₜ[R] bas R d α.2
  have ext : ∀ (z : ConePoly[R, S, M, d]) (T : Finset (M × BulkIndex[d])),
      T ⊆ T₁ ∪ T₂ →
      (∀ α : M × BulkIndex[d], Survives wt d N α.1 α.2 → α ∉ T →
        coneTensorCoefficient (S := S) d α.1 α.2 z = 0) →
      ∑ α ∈ T₁ ∪ T₂, f z α = ∑ α ∈ T, f z α := by
    intro z T hT h0
    refine (Finset.sum_subset hT fun α hα hαT => ?_).symm
    have hs : Survives wt d N α.1 α.2 := by
      rcases Finset.mem_union.mp hα with h | h
      · exact hT₁ α h
      · exact hT₂ α h
    simp only [f, h0 α hs hαT, TensorProduct.zero_tmul]
  refine ⟨T₁ ∪ T₂, fun α hα => ?_, fun α hs hα => ?_, ?_⟩
  · rcases Finset.mem_union.mp hα with h | h
    · exact hT₁ α h
    · exact hT₂ α h
  · rw [map_add, h0₁ α hs (fun h => hα (Finset.mem_union_left _ h)),
      h0₂ α hs (fun h => hα (Finset.mem_union_right _ h)), add_zero]
  · have hfa : ∀ α, f (x + y) α = f x α + f y α := fun α => by
      simp only [f, map_add, TensorProduct.add_tmul]
    have e : x + y - ∑ α ∈ T₁ ∪ T₂, f (x + y) α =
        (x - ∑ α ∈ T₁, f x α) + (y - ∑ α ∈ T₂, f y α) := by
      rw [Finset.sum_congr rfl fun α _ => hfa α, Finset.sum_add_distrib,
        ext x T₁ Finset.subset_union_left h0₁, ext y T₂ Finset.subset_union_right h0₂]
      abel
    change x + y - ∑ α ∈ T₁ ∪ T₂, f (x + y) α ∈ tgt.J N
    rw [e]
    exact add_mem hm₁ hm₂


private theorem expands_zero
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {d : {a : ℕ // 0 < a} → ℕ}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ}
    (tgt : ConeBulkCompletionData R S GS M degM wt d) (N : ℕ) :
    Expands tgt N 0 :=
  ⟨∅, by simp, fun α _ _ => map_zero _, by simpa using (tgt.J N).zero_mem⟩

private theorem expands_smul
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {d : {a : ℕ // 0 < a} → ℕ}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ}
    (tgt : ConeBulkCompletionData R S GS M degM wt d) (N : ℕ)
    (r : R) (x : ConePoly[R, S, M, d]) (hx : Expands tgt N x) :
    Expands tgt N (r • x) := by
  obtain ⟨T, hT, h0, hm⟩ := hx
  refine ⟨T, hT, fun α hs hα => by rw [map_smul, h0 α hs hα, smul_zero], ?_⟩
  have e : r • x - ∑ α ∈ T, (coneTensorCoefficient (S := S) d α.1 α.2 (r • x) ⊗ₜ[R]
        AddMonoidAlgebra.single α.1 (1 : R)) ⊗ₜ[R] bas R d α.2 =
      r • (x - ∑ α ∈ T, (coneTensorCoefficient (S := S) d α.1 α.2 x ⊗ₜ[R]
        AddMonoidAlgebra.single α.1 (1 : R)) ⊗ₜ[R] bas R d α.2) := by
    simp only [map_smul, TensorProduct.smul_tmul', smul_sub, Finset.smul_sum]
  rw [e]
  exact (tgt.J N).restrictScalars R |>.smul_mem r hm

/-- Membership of a generator of the level-`N` ideal. -/
private theorem gen_mem
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {d : {a : ℕ // 0 < a} → ℕ}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ}
    (tgt : ConeBulkCompletionData R S GS M degM wt d) (N : ℕ)
    (s : S) (m : AddMonoidAlgebra R M) (b : BulkPoly[R, d])
    (h : m ∈ AddMonoidAlgebra.supported R R {m : M | ((N + 1 : ℕ) : ℝ) ≤ wt m} ∨
      b ∈ (superPolyBulkFiltration R d).1 N) :
    (s ⊗ₜ[R] m) ⊗ₜ[R] b ∈ tgt.J N := by
  have : (s ⊗ₜ[R] m) ⊗ₜ[R] b ∈ (tgt.J N).restrictScalars R := by
    rw [tgt.J_eq N]
    exact Submodule.subset_span ⟨s, m, b, rfl, h⟩
  exact this


open Classical in
private theorem coef_base
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S]
    {d : {a : ℕ // 0 < a} → ℕ} {M : Type} [AddCommMonoid M]
    (s : S) (q : M) (r : R) (mb : BulkIndex[d]) (α : M × BulkIndex[d]) :
    coneTensorCoefficient (S := S) d α.1 α.2
        ((s ⊗ₜ[R] AddMonoidAlgebra.single q r) ⊗ₜ[R] bas R d mb) =
      if α = (q, mb) then r • s else 0 := by
  rw [coneTensorCoefficient_tmul]
  change ((bas R d).repr (bas R d mb)) α.2 • _ = _
  obtain ⟨q', mb'⟩ := α
  by_cases h1 : q = q' <;> by_cases h2 : mb = mb' <;>
    simp [Module.Basis.repr_self, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, h1, h2,
      eq_comm]

private theorem expands_base
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {d : {a : ℕ // 0 < a} → ℕ}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ}
    (tgt : ConeBulkCompletionData R S GS M degM wt d) (N : ℕ)
    (s : S) (q : M) (r : R) (mb : BulkIndex[d]) :
    Expands tgt N ((s ⊗ₜ[R] AddMonoidAlgebra.single q r) ⊗ₜ[R] bas R d mb) := by
  classical
  by_cases hs : Survives wt d N q mb
  · refine ⟨{(q, mb)}, by simpa using hs, fun α _ hα => ?_, ?_⟩
    · rw [coef_base, if_neg (by simpa using hα)]
    · rw [Finset.sum_singleton, coef_base, if_pos rfl, TensorProduct.smul_tmul,
        AddMonoidAlgebra.smul_single', mul_one, sub_self]
      exact (tgt.J N).zero_mem
  · refine ⟨∅, by simp, fun α hα _ => ?_, ?_⟩
    · rw [coef_base, if_neg]
      rintro rfl
      exact hs hα
    · rw [Finset.sum_empty]
      convert (gen_mem tgt N s (AddMonoidAlgebra.single q r) (bas R d mb) ?_) using 1
      · exact sub_zero ((s ⊗ₜ[R] AddMonoidAlgebra.single q r) ⊗ₜ[R] bas R d mb)
      by_cases hq : wt q < ((N + 1 : ℕ) : ℝ)
      · right
        refine ((superPolyBulkFiltration R d).2.2.2.2.2.2.2.2 N (bas R d mb)).mpr ?_
        intro mb' hmb'
        change ((bas R d).repr (bas R d mb)) mb' = 0
        rw [Module.Basis.repr_self, Finsupp.single_apply, if_neg]
        rintro rfl
        exact hs ⟨hq, hmb'⟩
      · left
        rw [AddMonoidAlgebra.mem_supported]
        intro x hx
        have : x = q := by
          by_contra hne
          simp [AddMonoidAlgebra.coeff_single, Ne.symm hne] at hx
        subst this
        exact not_lt.mp hq


private theorem expands_all
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {d : {a : ℕ // 0 < a} → ℕ}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ}
    (tgt : ConeBulkCompletionData R S GS M degM wt d) (N : ℕ)
    (x : ConePoly[R, S, M, d]) : Expands tgt N x := by
  induction x using TensorProduct.induction_on with
  | zero => exact expands_zero tgt N
  | add x y hx hy => exact expands_add tgt N x y hx hy
  | tmul y b =>
    induction y using TensorProduct.induction_on with
    | zero => rw [TensorProduct.zero_tmul]; exact expands_zero tgt N
    | add y z hy hz => rw [TensorProduct.add_tmul]; exact expands_add tgt N _ _ hy hz
    | tmul s m =>
      have hb : b ∈ Submodule.span R (Set.range (bas R d)) := by
        rw [(bas R d).span_eq]; trivial
      induction hb using Submodule.span_induction with
      | mem b hb =>
        obtain ⟨mb, rfl⟩ := hb
        induction m using AddMonoidAlgebra.induction_linear with
        | zero => rw [TensorProduct.tmul_zero, TensorProduct.zero_tmul]; exact expands_zero tgt N
        | add m₁ m₂ h₁ h₂ =>
          rw [TensorProduct.tmul_add, TensorProduct.add_tmul]; exact expands_add tgt N _ _ h₁ h₂
        | single q r => exact expands_base tgt N s q r mb
      | zero => rw [TensorProduct.tmul_zero]; exact expands_zero tgt N
      | add b₁ b₂ _ _ h₁ h₂ => rw [TensorProduct.tmul_add]; exact expands_add tgt N _ _ h₁ h₂
      | smul r b _ h => rw [TensorProduct.tmul_smul]; exact expands_smul tgt N r _ h

/-- If every surviving cone-tensor coefficient of `x` vanishes, then `x` lies in the
level-`N` ideal. The finite expansion of `x` retains only surviving monomials, so the
hypothesis kills that sum and leaves `x` in the ideal. -/
theorem mem_level_of_coneTensorCoefficient_eq_zero
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {d : {a : ℕ // 0 < a} → ℕ}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ}
    (tgt : ConeBulkCompletionData R S GS M degM wt d) (N : ℕ)
    (x : ConePoly[R, S, M, d])
    (h : ∀ (q : M) (mb : BulkIndex[d]),
      wt q < ((N + 1 : ℕ) : ℝ) →
        ((∀ a : EvenIdx[d], (a.1.1 ≤ N + 1 → mb.1 a < N + 1) ∧
            (N + 1 < a.1.1 → mb.1 a = 0)) ∧
          (∀ a ∈ mb.2, a.1.1 ≤ N + 1 ∧ 0 < N)) →
        coneTensorCoefficient (S := S) d q mb x = 0) :
    x ∈ tgt.J N := by
  classical
  obtain ⟨T, hT, -, hrest⟩ := expands_all tgt N x
  set s := ∑ α ∈ T, (coneTensorCoefficient (S := S) d α.1 α.2 x ⊗ₜ[R]
      AddMonoidAlgebra.single α.1 (1 : R)) ⊗ₜ[R] bas R d α.2 with hsdef
  have hsum : s = 0 := by
    rw [hsdef]
    refine Finset.sum_eq_zero fun α hα => ?_
    have hsurv := hT α hα
    rw [h α.1 α.2 hsurv.1 hsurv.2, TensorProduct.zero_tmul, TensorProduct.zero_tmul]
  have heq : x - s = x := by
    rw [hsum]
    abel
  exact heq ▸ hrest

/-- The level-`N` ideal is closed under right multiplication. -/
private theorem mem_mul_right
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {d : {a : ℕ // 0 < a} → ℕ}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ}
    (tgt : ConeBulkCompletionData R S GS M degM wt d) (N : ℕ)
    (x : ConePoly[R, S, M, d]) (hx : x ∈ tgt.J N) (y : ConePoly[R, S, M, d]) :
    x * y ∈ tgt.J N := by
  letI : NonUnitalNonAssocSemiring ConePoly[R, S, M, d] := inferInstance
  have hx' : x ∈ (tgt.J N).restrictScalars R := hx
  rw [tgt.J_eq N] at hx'
  clear hx
  induction hx' using Submodule.span_induction with
  | zero => rw [zero_mul]; exact (tgt.J N).zero_mem
  | add x₁ x₂ _ _ h₁ h₂ => rw [add_mul]; exact add_mem h₁ h₂
  | smul r x _ h =>
    rw [smul_mul_assoc]; exact (tgt.J N).restrictScalars R |>.smul_mem r h
  | mem g hg =>
    obtain ⟨s, m, b, rfl, hmb⟩ := hg
    induction y using TensorProduct.induction_on with
    | zero => rw [mul_zero]; exact (tgt.J N).zero_mem
    | add y z hy hz => rw [mul_add]; exact add_mem hy hz
    | tmul y b' =>
      induction y using TensorProduct.induction_on with
      | zero => rw [TensorProduct.zero_tmul, mul_zero]; exact (tgt.J N).zero_mem
      | add y z hy hz => rw [TensorProduct.add_tmul, mul_add]; exact add_mem hy hz
      | tmul s' m' =>
        have e : ((s ⊗ₜ[R] m) ⊗ₜ[R] b) * ((s' ⊗ₜ[R] m') ⊗ₜ[R] b') =
            ((s' ⊗ₜ[R] m') ⊗ₜ[R] (1 : BulkPoly[R, d])) * ((s ⊗ₜ[R] m) ⊗ₜ[R] (b * b')) := by
          simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_comm s' s, mul_comm m' m]
        rw [e]
        refine Ideal.mul_mem_left _ _ (gen_mem tgt N s m (b * b') ?_)
        rcases hmb with hm | hb
        · exact Or.inl hm
        · right
          haveI := (superPolyBulkFiltration R d).2.2.2.2.2.1 N
          exact Ideal.mul_mem_right _ _ hb

/-- The scalar `(c ⊗ 1) ⊗ 1` is central. -/
private theorem scalar_comm
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S]
    {d : {a : ℕ // 0 < a} → ℕ} {M : Type} [AddCommMonoid M]
    (c : S) (z : ConePoly[R, S, M, d]) :
    ((c ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] (1 : BulkPoly[R, d])) * z =
      z * ((c ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] (1 : BulkPoly[R, d])) := by
  letI : NonUnitalNonAssocSemiring ConePoly[R, S, M, d] := inferInstance
  induction z using TensorProduct.induction_on with
  | zero => rw [mul_zero, zero_mul]
  | add x y hx hy => rw [mul_add, add_mul, hx, hy]
  | tmul y b =>
    induction y using TensorProduct.induction_on with
    | zero => rw [TensorProduct.zero_tmul, mul_zero, zero_mul]
    | add y z hy hz => rw [TensorProduct.add_tmul, mul_add, add_mul, hy, hz]
    | tmul s m =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, mul_comm c s]


/-- Elements whose Laurent coefficients vanish in all `Z`-exponents up to `j`. -/
private def InK {R : Type} [CommRing R] {degZ degA : ℤ} {S : Type} [CommRing S] [Algebra R S]
    {GS : ℤ → Submodule R S} (laur : LaurentCompletionPresentation R degZ degA S GS) (j : ℕ)
    (s : S) : Prop :=
  ∀ i ≤ j, ∀ k : ℤ, laur.1.2.2 i k s = 0

private theorem inK_sum {R : Type} [CommRing R] {degZ degA : ℤ} {S : Type} [CommRing S]
    [Algebra R S] {GS : ℤ → Submodule R S} (laur : LaurentCompletionPresentation R degZ degA S GS)
    (j : ℕ) {ι : Type} (T : Finset ι) (f : ι → S) (hf : ∀ i ∈ T, InK laur j (f i)) :
    InK laur j (∑ i ∈ T, f i) := by
  intro i hi k
  rw [map_sum]
  exact Finset.sum_eq_zero fun x hx => hf x hx i hi k

/-- The vanishing locus is an ideal. -/
private theorem inK_mul {R : Type} [CommRing R] {degZ degA : ℤ} {S : Type} [CommRing S]
    [Algebra R S] {GS : ℤ → Submodule R S} (laur : LaurentCompletionPresentation R degZ degA S GS)
    (j : ℕ) (s t : S) (hs : InK laur j s) : InK laur j (s * t) := by
  classical
  letI : DirectSum.Decomposition GS := laur.2.1.chooseDecomposition
  have hoff : ∀ (w : ℤ) (x : S), x ∈ GS w → ∀ (i : ℕ) (k : ℤ), w ≠ (i : ℤ) * degZ + k * degA →
      laur.1.2.2 i k x = 0 := by
    intro w x hx i k hne
    have h := laur.2.2.2.2.2.2.2.2.1 i k w ((laur.1.1 w).symm ⟨x, hx⟩) hne
    simpa using h
  have hcomp : ∀ w : ℤ, InK laur j (DirectSum.decompose GS s w : S) := by
    intro w i hi k
    by_cases hw : w = (i : ℤ) * degZ + k * degA
    · subst hw
      have := hs i hi k
      rw [← DirectSum.sum_support_decompose GS s, map_sum,
        Finset.sum_eq_single ((i : ℤ) * degZ + k * degA)] at this
      · exact this
      · intro b _ hb
        exact hoff b _ (DirectSum.decompose GS s b).2 i k hb
      · intro hnot
        rw [DFinsupp.notMem_support_iff.mp hnot, ZeroMemClass.coe_zero, map_zero]
    · exact hoff w _ (DirectSum.decompose GS s w).2 i k hw
  rw [← DirectSum.sum_support_decompose GS s, ← DirectSum.sum_support_decompose GS t,
    Finset.sum_mul]
  refine inK_sum laur j _ _ fun u _ => ?_
  rw [Finset.mul_sum]
  refine inK_sum laur j _ _ fun v _ => ?_
  exact coneLaurentProductTest_homogeneousVanishing R degZ degA S GS laur j u v
    (DirectSum.decompose GS s u) (DirectSum.decompose GS t v) (hcomp u)

private theorem term_eq
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S]
    {d : {a : ℕ // 0 < a} → ℕ} {M : Type} [AddCommMonoid M]
    (c : S) (q : M) (e : BulkPoly[R, d]) :
    ((c ⊗ₜ[R] AddMonoidAlgebra.single q (1 : R)) ⊗ₜ[R] e : ConePoly[R, S, M, d]) =
      ((c ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] (1 : BulkPoly[R, d])) *
        (((1 : S) ⊗ₜ[R] AddMonoidAlgebra.single q (1 : R)) ⊗ₜ[R] e) := by
  simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

private theorem right_mul
    {R : Type} [CommRing R] {degZ degA : ℤ} {S : Type} [CommRing S] [Algebra R S]
    {GS : ℤ → Submodule R S} (laur : LaurentCompletionPresentation R degZ degA S GS)
    {d : {a : ℕ // 0 < a} → ℕ}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ}
    (tgt : ConeBulkCompletionData R S GS M degM wt d) (N j : ℕ)
    (x y : ConePoly[R, S, M, d])
    (hx : ∀ q mb, Survives wt d N q mb → InK laur j (coneTensorCoefficient (S := S) d q mb x))
    (q : M) (mb : BulkIndex[d]) (hs : Survives wt d N q mb) :
    InK laur j (coneTensorCoefficient (S := S) d q mb (x * y)) ∧
      InK laur j (coneTensorCoefficient (S := S) d q mb (y * x)) := by
  letI : Ring ConePoly[R, S, M, d] := inferInstance
  obtain ⟨T, hT, -, hrest⟩ := expands_all tgt N x
  set xs := ∑ α ∈ T, (coneTensorCoefficient (S := S) d α.1 α.2 x ⊗ₜ[R]
        AddMonoidAlgebra.single α.1 (1 : R)) ⊗ₜ[R] bas R d α.2 with hxs
  have hsplit : x = xs + (x - xs) := by abel
  have h0 : coneTensorCoefficient (S := S) d q mb ((x - xs) * y) = 0 :=
    coef_eq_zero_of_mem tgt N _ (mem_mul_right tgt N _ hrest y) q mb hs
  have h0' : coneTensorCoefficient (S := S) d q mb (y * (x - xs)) = 0 :=
    coef_eq_zero_of_mem tgt N _ (Ideal.mul_mem_left _ y hrest) q mb hs
  constructor
  · rw [hsplit, add_mul, map_add, h0, add_zero, hxs, Finset.sum_mul, map_sum]
    refine inK_sum laur j T _ fun α hα => ?_
    rw [term_eq, mul_assoc, coef_scalar_mul]
    exact inK_mul laur j _ _ (hx α.1 α.2 (hT α hα))
  · rw [hsplit, mul_add, map_add, h0', add_zero, hxs, Finset.mul_sum, map_sum]
    refine inK_sum laur j T _ fun α hα => ?_
    rw [term_eq, ← mul_assoc, ← scalar_comm, mul_assoc, coef_scalar_mul]
    exact inK_mul laur j _ _ (hx α.1 α.2 (hT α hα))

/-- Surviving tests up to the output polynomial exponent determine a product test. -/
@[blueprint "cone_laurent_product_test"]
theorem coneLaurentProductTest
    (R : Type) [CommRing R]
    (degZ degA : ℤ)
    (S : Type) [CommRing S] [Algebra R S] (GS : ℤ → Submodule R S)
    (laur : LaurentCompletionPresentation R degZ degA S GS)
    (d : {a : ℕ // 0 < a} → ℕ)
    (M_tgt : Type) [AddCommMonoid M_tgt] (degTgt : M_tgt →+ ℤ) (wtTgt : M_tgt →+ ℝ)
    (tgt : ConeBulkCompletionData R S GS M_tgt degTgt wtTgt d)
    (u v : ℤ) (a A : tgt.grading u) (b B : tgt.grading v) (N j : ℕ)
    (ha : ∀ (i : ℕ) (k : ℤ) (q : M_tgt) (mb : BulkIndex[d]),
      i ≤ j → wtTgt q < ((N + 1 : ℕ) : ℝ) → ((∀ a : EvenIdx[d], (a.1.1 ≤ N + 1 → mb.1 a < N + 1) ∧
        (N + 1 < a.1.1 → mb.1 a = 0)) ∧
      (∀ a ∈ mb.2, a.1.1 ≤ N + 1 ∧ 0 < N)) →
      laur.1.2.2 i k (coneTensorCoefficient (S := S) d q mb a.1) =
        laur.1.2.2 i k (coneTensorCoefficient (S := S) d q mb A.1))
    (hb : ∀ (i : ℕ) (k : ℤ) (q : M_tgt) (mb : BulkIndex[d]),
      i ≤ j → wtTgt q < ((N + 1 : ℕ) : ℝ) → ((∀ a : EvenIdx[d], (a.1.1 ≤ N + 1 → mb.1 a < N + 1) ∧
        (N + 1 < a.1.1 → mb.1 a = 0)) ∧
      (∀ a ∈ mb.2, a.1.1 ≤ N + 1 ∧ 0 < N)) →
      laur.1.2.2 i k (coneTensorCoefficient (S := S) d q mb b.1) =
        laur.1.2.2 i k (coneTensorCoefficient (S := S) d q mb B.1))
    (k : ℤ) (q : M_tgt) (mb : BulkIndex[d]) :
    wtTgt q < ((N + 1 : ℕ) : ℝ) → ((∀ a : EvenIdx[d], (a.1.1 ≤ N + 1 → mb.1 a < N + 1) ∧
        (N + 1 < a.1.1 → mb.1 a = 0)) ∧
      (∀ a ∈ mb.2, a.1.1 ≤ N + 1 ∧ 0 < N)) →
    laur.1.2.2 j k (coneTensorCoefficient (S := S) d q mb (a.1 * b.1)) =
      laur.1.2.2 j k (coneTensorCoefficient (S := S) d q mb (A.1 * B.1)) := by
  intro hq hs
  letI : Ring ConePoly[R, S, M_tgt, d] := inferInstance
  have hdiff : ∀ (x X : ConePoly[R, S, M_tgt, d]),
      (∀ (i : ℕ) (k : ℤ) (q : M_tgt) (mb : BulkIndex[d]), i ≤ j → Survives wtTgt d N q mb →
        laur.1.2.2 i k (coneTensorCoefficient (S := S) d q mb x) =
          laur.1.2.2 i k (coneTensorCoefficient (S := S) d q mb X)) →
      ∀ q mb, Survives wtTgt d N q mb →
        InK laur j (coneTensorCoefficient (S := S) d q mb (x - X)) := by
    intro x X h q mb hsv i hi k
    rw [map_sub, map_sub, sub_eq_zero]
    exact h i k q mb hi hsv
  have hA := hdiff a.1 A.1 (fun i k q mb hi hsv => ha i k q mb hi hsv.1 hsv.2)
  have hB := hdiff b.1 B.1 (fun i k q mb hi hsv => hb i k q mb hi hsv.1 hsv.2)
  have e : a.1 * b.1 - A.1 * B.1 = (a.1 - A.1) * b.1 + A.1 * (b.1 - B.1) := by
    rw [sub_mul, mul_sub]; abel
  rw [← sub_eq_zero, ← map_sub, ← map_sub, e, map_add, map_add,
    (right_mul laur tgt N j _ b.1 hA q mb ⟨hq, hs⟩).1 j le_rfl k,
    (right_mul laur tgt N j _ A.1 hB q mb ⟨hq, hs⟩).2 j le_rfl k, add_zero]

end HodgeAtoms.BlowupCoefficientRings
