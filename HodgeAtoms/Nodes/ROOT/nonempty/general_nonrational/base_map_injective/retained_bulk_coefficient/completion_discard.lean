module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_dense_range
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology.degreewiseCompletionLevelLift_continuous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator.api
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.retained_bulk_coefficient.superpoly_discard

public section

open scoped TensorProduct DirectSum

universe u v w

namespace HodgeAtoms

open BlowupCoefficientRings

/-- The level-`n` lift of `f` restricts to `f` along the canonical map. -/
theorem degreewiseCompletionLevelLift_canonicalMap
    {R : Type v} [CommRing R] {P : Type u} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (q : QuotientComponentProductData G K J alg_mem hmul) (n : ℕ)
    {N : Type w} [AddCommGroup N] [Module R N] (f : P →ₗ[R] N) (hf : ∀ x ∈ J n, f x = 0)
    (x : P) :
    degreewiseCompletionLevelLift q n f hf (degreewiseCompletionCanonicalMap q x) = f x := by
  classical
  obtain ⟨y, rfl⟩ := q.internal.2 x
  induction y using DirectSum.induction_on with
  | zero => simp
  | of w g =>
    rw [DirectSum.coeAddMonoidHom_of, degreewiseCompletionCanonicalMap_of_mem]
    refine degreewiseCompletionLevelLift_of q n f hf w _ g ?_
    have h : (TauCeti.ModuleTower.toLimQuotients (K w) (q.kernel_antitone w) g).val n =
        TauCeti.ModuleTower.quotientsπ (K w) (q.kernel_antitone w) n g :=
      TauCeti.ModuleTower.coe_toLimQuotients_apply (K w) (q.kernel_antitone w) g n
    rw [h, TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ]
  | add a b ha hb => simp only [map_add, ha, hb]

section

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkPoly[" R ", " d "]" =>
  (MvPolynomial EvenIdx[d] R ⊗[R] ExteriorAlgebra R (OddIdx[d] →₀ R))

/-- The linear map of the odd coordinates which sets the discarded ones to zero. -/
private theorem exists_oddDiscard (R : Type) [CommRing R] {O : Type} (p : O → Prop) :
    ∃ κ : (O →₀ R) →ₗ[R] (O →₀ R), ∀ a : O,
      (p a → κ (Finsupp.single a 1) = 0) ∧
        (¬ p a → κ (Finsupp.single a 1) = Finsupp.single a 1) := by
  classical
  refine ⟨(Finsupp.basisSingleOne (R := R) (ι := O)).constr R
    (fun a => if p a then 0 else Finsupp.single a 1), fun a => ?_⟩
  have h := (Finsupp.basisSingleOne (R := R) (ι := O)).constr_basis R
    (fun a => if p a then (0 : O →₀ R) else Finsupp.single a 1) a
  rw [Finsupp.coe_basisSingleOne] at h
  exact ⟨fun ha => h.trans (ite_eq_left ha), fun ha => h.trans (ite_eq_right ha)⟩

/-- A continuous algebra endomorphism of a cone-bulk completion which fixes the bulk-free pure
tensors, kills the bulk generators with labels in `discard` and fixes the other ones, does not
change the coefficient at a curve class and an even bulk monomial in the other variables. -/
theorem coneBulkCoefficient_discard
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d)
    (discard : Set {k : ℕ // 0 < k})
    (σ : degreewiseBulkCoordinateCompletion data.quotData →ₐ[R]
      degreewiseBulkCoordinateCompletion data.quotData)
    (hσ : @Continuous _ _ (degreewiseCompletionTopology data.quotData)
      (degreewiseCompletionTopology data.quotData) σ)
    (hfree : ∀ (s : S) (m : AddMonoidAlgebra R M),
      σ (degreewiseCompletionCanonicalMap data.quotData
          ((s ⊗ₜ[R] m) ⊗ₜ[R] (1 : BulkPoly[R, d]))) =
        degreewiseCompletionCanonicalMap data.quotData ((s ⊗ₜ[R] m) ⊗ₜ[R] 1))
    (hkill : ∀ k ∈ discard, σ (degreewiseCompletionCanonicalMap data.quotData
      (((1 : S) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] natBulkGenerator R d k)) = 0)
    (hkeep : ∀ k ∉ discard, σ (degreewiseCompletionCanonicalMap data.quotData
      (((1 : S) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] natBulkGenerator R d k)) =
        degreewiseCompletionCanonicalMap data.quotData
          (((1 : S) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] natBulkGenerator R d k))
    (c : M) (J : EvenIdx[d] →₀ ℕ) (hJ : ∀ a ∈ J.support, a.1 ∉ discard)
    (x : degreewiseBulkCoordinateCompletion data.quotData) :
    coneBulkCoefficient data c (J, ∅) (σ x) = coneBulkCoefficient data c (J, ∅) x := by
  classical
  let can := degreewiseCompletionCanonicalMap data.quotData
  obtain ⟨κ, hκ⟩ := exists_oddDiscard R (fun a : OddIdx[d] => a.1 ∈ discard)
  let ρ : BulkPoly[R, d] →ₐ[R] BulkPoly[R, d] := Algebra.TensorProduct.map
    (MvPolynomial.aeval (fun a : EvenIdx[d] =>
      if a.1 ∈ discard then 0 else MvPolynomial.X a)) (ExteriorAlgebra.map κ)
  let inc : BulkPoly[R, d] →ₐ[R] ((S ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkPoly[R, d]) :=
    Algebra.TensorProduct.includeRight
  have hcoef : ∀ y, coneBulkCoefficient data c (J, ∅) (can y) =
      coneTensorCoefficient (R := R) (S := S) (M := M) d c (J, ∅) y := fun y =>
    (coneBulkCoefficient_eq_levelLift data c (J, ∅) (can y)).trans
      (degreewiseCompletionLevelLift_canonicalMap data.quotData _ _ _ y)
  -- The endomorphism is `ρ` on the bulk variables.
  have hbulk : (σ.comp (can.comp inc)) = (can.comp inc).comp ρ := by
    apply Algebra.TensorProduct.ext
    · apply MvPolynomial.algHom_ext
      intro a
      have hg : (MvPolynomial.X a ⊗ₜ[R] (1 : ExteriorAlgebra R (OddIdx[d] →₀ R)) :
          BulkPoly[R, d]) = natBulkGenerator R d a.1 :=
        (natBulkGenerator_of_even R d a.1 a.2).symm
      change σ (can (((1 : S) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R]
          (MvPolynomial.X a ⊗ₜ[R] 1))) =
        can (inc (ρ (MvPolynomial.X a ⊗ₜ[R] 1)))
      have hρ : ρ (MvPolynomial.X a ⊗ₜ[R] 1) =
          (if a.1 ∈ discard then 0 else MvPolynomial.X a) ⊗ₜ[R] 1 := by
        rw [Algebra.TensorProduct.map_tmul, MvPolynomial.aeval_X, map_one]
      rw [hρ]
      by_cases ha : a.1 ∈ discard
      · rw [ite_eq_left ha, TensorProduct.zero_tmul, map_zero, map_zero, hg]
        exact hkill a.1 ha
      · rw [ite_eq_right ha, hg]
        exact hkeep a.1 ha
    · apply ExteriorAlgebra.hom_ext
      refine Finsupp.lhom_ext' fun a => LinearMap.ext_ring ?_
      have hg : ((1 : MvPolynomial EvenIdx[d] R) ⊗ₜ[R]
          ExteriorAlgebra.ι R (Finsupp.single a (1 : R)) : BulkPoly[R, d]) =
          natBulkGenerator R d a.1 := (natBulkGenerator_of_odd R d a.1 a.2).symm
      change σ (can (((1 : S) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R]
          (1 ⊗ₜ[R] ExteriorAlgebra.ι R (Finsupp.single a (1 : R))))) =
        can (inc (ρ (1 ⊗ₜ[R] ExteriorAlgebra.ι R (Finsupp.single a (1 : R)))))
      have hρ : ρ (1 ⊗ₜ[R] ExteriorAlgebra.ι R (Finsupp.single a (1 : R))) =
          1 ⊗ₜ[R] ExteriorAlgebra.ι R (κ (Finsupp.single a 1)) := by
        rw [Algebra.TensorProduct.map_tmul, map_one, ExteriorAlgebra.map_apply_ι]
      rw [hρ]
      by_cases ha : a.1 ∈ discard
      · rw [(hκ a).1 ha, map_zero, TensorProduct.tmul_zero, map_zero, map_zero, hg]
        exact hkill a.1 ha
      · rw [(hκ a).2 ha, hg]
        exact hkeep a.1 ha
  -- The two sides agree on the image of the polynomial algebra.
  have hraw : ∀ y, coneBulkCoefficient data c (J, ∅) (σ (can y)) =
      coneBulkCoefficient data c (J, ∅) (can y) := by
    intro y
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
    | tmul t p =>
      induction t using TensorProduct.inductionOn with
      | add t₁ t₂ h₁ h₂ => rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, h₁, h₂]
      | tmul s m =>
        have hsplit : ∀ p' : BulkPoly[R, d],
            can ((s ⊗ₜ[R] m) ⊗ₜ[R] p') = can ((s ⊗ₜ[R] m) ⊗ₜ[R] 1) * can (inc p') := by
          intro p'
          rw [← map_mul]
          refine congrArg can ?_
          change _ = ((s ⊗ₜ[R] m) ⊗ₜ[R] (1 : BulkPoly[R, d])) *
            ((1 : S ⊗[R] AddMonoidAlgebra R M) ⊗ₜ[R] p')
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        have hσp : σ (can ((s ⊗ₜ[R] m) ⊗ₜ[R] p)) = can ((s ⊗ₜ[R] m) ⊗ₜ[R] ρ p) := by
          rw [hsplit p, map_mul, hfree s m, hsplit (ρ p)]
          exact congrArg _ (DFunLike.congr_fun hbulk p)
        rw [hσp, hcoef, hcoef, coneTensorCoefficient_tmul, coneTensorCoefficient_tmul]
        congr 1
        exact superPoly_repr_map_discard (fun a : EvenIdx[d] => a.1 ∈ discard) κ J hJ p
  -- Both sides are continuous for the discrete topology on the coefficients.
  let _ : TopologicalSpace (degreewiseBulkCoordinateCompletion data.quotData) :=
    degreewiseCompletionTopology data.quotData
  let _ : TopologicalSpace S := ⊥
  have : DiscreteTopology S := ⟨rfl⟩
  have hc : Continuous (coneBulkCoefficient data c (J, ∅)) := by
    refine (degreewiseCompletionLevelLift_continuous data.quotData
      (coneBulkCoefficientLevel wt c (J, ∅)) (coneTensorCoefficient d c (J, ∅))
      (coneTensorCoefficient_eq_zero_of_mem data c (J, ∅))).congr fun y => ?_
    exact (coneBulkCoefficient_eq_levelLift data c (J, ∅) y).symm
  have hdense := (degreewiseCompletionDenseRange data.quotData).2
  refine congrFun (Continuous.ext_on hdense (hc.comp hσ) hc ?_) x
  rintro _ ⟨y, rfl⟩
  exact hraw y

end

end HodgeAtoms
