module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_cone_bulk_coefficient_canonical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology.degreewiseCompletionLevelLift_continuous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.degreewise_limit_in_mem_closure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_ext.coefficient_separation

public section

open scoped TensorProduct DirectSum

namespace HodgeAtoms

open BlowupCoefficientRings

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])

/-- A bulk polynomial of parity `p` has no coefficient at a monomial whose number of odd factors
has the other parity. -/
theorem natBulk_repr_eq_zero_of_parity {R : Type} [CommRing R] (d : {a : ℕ // 0 < a} → ℕ)
    (p : ZMod 2) (b : NatBulkSuperPolynomialAlgebra R d)
    (hb : b ∈ (⨆ w : ℤ, CountableSuperPolynomialAlgebra.homogeneousComponent R d (w, p)))
    (mb : BulkIndex[d]) (hmb : ((mb.2.card : ℕ) : ZMod 2) ≠ p) :
    ((MvPolynomial.basisMonomials EvenIdx[d] R).tensorProduct
      (Finsupp.basisSingleOne (R := R) (ι := OddIdx[d])).ExteriorAlgebra).repr b mb = 0 := by
  let B := (MvPolynomial.basisMonomials EvenIdx[d] R).tensorProduct
    (Finsupp.basisSingleOne (R := R) (ι := OddIdx[d])).ExteriorAlgebra
  refine Submodule.iSup_induction
    (fun w : ℤ => CountableSuperPolynomialAlgebra.homogeneousComponent R d (w, p))
    (motive := fun x => B.repr x mb = 0) hb (fun w x hx => ?_) (by simp)
    (fun x y hx hy => by rw [map_add, Finsupp.add_apply, hx, hy, add_zero])
  change x ∈ Submodule.span R
    (B '' {m | CountableSuperPolynomialAlgebra.monomialBidegree d m = (w, p)}) at hx
  refine Submodule.span_induction (p := fun x _ => B.repr x mb = 0) ?_ (by simp)
    (fun x y _ _ hx hy => by rw [map_add, Finsupp.add_apply, hx, hy, add_zero])
    (fun r x _ hx => by rw [map_smul, Finsupp.smul_apply, hx, smul_zero]) hx
  rintro _ ⟨m, hm, rfl⟩
  rw [Module.Basis.repr_self, Finsupp.single_apply]
  refine ite_eq_right fun h => hmb ?_
  have h2 := congrArg Prod.snd (show CountableSuperPolynomialAlgebra.monomialBidegree d m = (w, p)
    from hm)
  rw [CountableSuperPolynomialAlgebra.monomialBidegree_def] at h2
  rw [← h]
  exact h2

/-- A cone-and-bulk polynomial of parity `p` has no coefficient at a bulk monomial whose number of
odd factors has the other parity. -/
theorem coneTensorCoefficient_eq_zero_of_parity {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {M : Type} [AddCommMonoid M] (d : {a : ℕ // 0 < a} → ℕ) (p : ZMod 2)
    (y : (S ⊗[R] AddMonoidAlgebra R M) ⊗[R] NatBulkSuperPolynomialAlgebra R d)
    (hy : y ∈ (coneBulkPureTensorSpan R S M d ⊤
      ((⨆ w : ℤ, CountableSuperPolynomialAlgebra.homogeneousComponent R d (w, p)).map
        (bulkSuperParityEquiv R d).toLinearMap)).comap
      (TensorProduct.congr (LinearEquiv.refl R (S ⊗[R] AddMonoidAlgebra R M))
        (bulkSuperParityEquiv R d)).toLinearMap)
    (c : M) (mb : BulkIndex[d]) (hmb : ((mb.2.card : ℕ) : ZMod 2) ≠ p) :
    coneTensorCoefficient (R := R) (S := S) (M := M) d c mb y = 0 := by
  let SM := S ⊗[R] AddMonoidAlgebra R M
  let φ : (SM ⊗[R] NatBulkSuperPolynomialAlgebra R d) ≃ₗ[R]
      (SM ⊗[R] BulkSuperPolynomialAlgebra R (fun a => (d a : ℤ))) :=
    TensorProduct.congr (LinearEquiv.refl R SM) (bulkSuperParityEquiv R d)
  let f : (SM ⊗[R] BulkSuperPolynomialAlgebra R (fun a => (d a : ℤ))) →ₗ[R] S :=
    coneTensorCoefficient (R := R) (S := S) (M := M) d c mb ∘ₗ φ.symm.toLinearMap
  have hfa : ∀ z, f z = coneTensorCoefficient (R := R) (S := S) (M := M) d c mb (φ.symm z) := fun _ => rfl
  have hy' : φ y ∈ coneBulkPureTensorSpan R S M d ⊤
      ((⨆ w : ℤ, CountableSuperPolynomialAlgebra.homogeneousComponent R d (w, p)).map
        (bulkSuperParityEquiv R d).toLinearMap) := hy
  have hf : f (φ y) = 0 := by
    refine Submodule.span_induction (p := fun z _ => f z = 0) ?_ (map_zero f)
      (fun x z _ _ hx hz => by rw [map_add, hx, hz, add_zero])
      (fun r x _ hx => by rw [map_smul, hx, smul_zero]) hy'
    rintro _ ⟨s, -, m, b, hb, rfl⟩
    obtain ⟨b0, hb0, rfl⟩ := Submodule.mem_map.mp hb
    have hpre : φ.symm ((s ⊗ₜ[R] m) ⊗ₜ[R] (bulkSuperParityEquiv R d).toLinearMap b0) =
        (s ⊗ₜ[R] m) ⊗ₜ[R] b0 := by
      apply φ.injective
      rw [LinearEquiv.apply_symm_apply]
      simp [φ]
    refine ((hfa _).trans (congrArg (coneTensorCoefficient (R := R) (S := S) (M := M) d c mb) hpre)).trans ?_
    refine (coneTensorCoefficient_tmul d c mb s m b0).trans ?_
    rw [natBulk_repr_eq_zero_of_parity d p b0 hb0 mb hmb, zero_smul]
  have h : f (φ y) = coneTensorCoefficient (R := R) (S := S) (M := M) d c mb y :=
    (hfa _).trans (congrArg (coneTensorCoefficient (R := R) (S := S) (M := M) d c mb) (φ.symm_apply_apply y))
  exact h.symm.trans hf

variable {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
  {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}

/-- In an actual cone-and-bulk structure an element of parity `p` has no coefficient at a bulk
monomial whose number of odd factors has the other parity. -/
theorem coneBulkCoefficient_eq_zero_of_mem_parity
    (data : ConeBulkCompletionData R S GS M degM wt d) {A : Type} [Ring A] [Algebra R A]
    (e : A ≃ₐ[R] coneBulkCompletedAlgebra data) (grading : ℤ × ZMod 2 → Submodule R A)
    (𝒜 : ZMod 2 → Submodule R A) (F : ℕ → Ideal A)
    (hstruct : IsActualConeBulkStructure data e grading 𝒜 F) {p : ZMod 2} {x : A} (hx : x ∈ 𝒜 p)
    (c : M) (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
      Finset {a : {n : ℕ // 0 < n} // Odd (d a)}) (hmb : ((mb.2.card : ℕ) : ZMod 2) ≠ p) :
    coneBulkCoefficient data c mb (e x) = 0 := by
  have hlim := (((isActualConeBulkStructure_iff data e grading 𝒜 F).mp hstruct).2.1 p x).mp hx
  have hcl := degreewiseLimitIn_mem_closure data.quotData _ (e x) hlim
  letI : TopologicalSpace (degreewiseBulkCoordinateCompletion data.quotData) :=
    degreewiseCompletionTopology data.quotData
  letI : TopologicalSpace S := ⊥
  have : DiscreteTopology S := ⟨rfl⟩
  have hcoef : Continuous (coneBulkCoefficient data c mb) := by
    have h := degreewiseCompletionLevelLift_continuous data.quotData _ _
      (coneTensorCoefficient_eq_zero_of_mem data c mb)
    exact (funext fun y => coneBulkCoefficient_eq_levelLift data c mb y) ▸ h
  refine closure_minimal (t := {y | coneBulkCoefficient data c mb y = 0}) ?_
    ((isClosed_discrete ({0} : Set S)).preimage hcoef) hcl
  rintro _ ⟨y, hy, rfl⟩
  exact (finiteConeBulkCoefficientCanonical data c mb y).trans
    (coneTensorCoefficient_eq_zero_of_parity d p y hy c mb hmb)

/-- A map which creates no new nonzero coefficients preserves the parity in an actual
cone-and-bulk structure. -/
theorem mem_parity_of_coefficient_support
    (data : ConeBulkCompletionData R S GS M degM wt d) {A : Type} [Ring A] [Algebra R A]
    (e : A ≃ₐ[R] coneBulkCompletedAlgebra data) (grading : ℤ × ZMod 2 → Submodule R A)
    (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜] (F : ℕ → Ideal A)
    (hstruct : IsActualConeBulkStructure data e grading 𝒜 F) (E : A → A)
    (hE : ∀ c mb x, coneBulkCoefficient data c mb (e x) = 0 →
      coneBulkCoefficient data c mb (e (E x)) = 0) {p : ZMod 2} {x : A} (hx : x ∈ 𝒜 p) :
    E x ∈ 𝒜 p := by
  classical
  have hsum : E x = ∑ i : ZMod 2, ((DirectSum.decompose 𝒜 (E x) i : 𝒜 i) : A) := by
    refine (DirectSum.sum_support_decompose 𝒜 (E x)).symm.trans
      (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_)
    rw [DFinsupp.notMem_support_iff.mp hi, ZeroMemClass.coe_zero]
  have hcoef : ∀ (i : ZMod 2) (c : M) (mb), ((mb.2.card : ℕ) : ZMod 2) ≠ i →
      coneBulkCoefficient data c mb (e (DirectSum.decompose 𝒜 (E x) i : 𝒜 i)) = 0 :=
    fun i c mb h => coneBulkCoefficient_eq_zero_of_mem_parity data e grading 𝒜 F hstruct
      (SetLike.coe_mem _) c mb h
  have hzero : ∀ i : ZMod 2, i ≠ p → ((DirectSum.decompose 𝒜 (E x) i : 𝒜 i) : A) = 0 := by
    intro i hi
    refine e.injective ((coneBulkCoefficient_separation data _ fun c mb => ?_).trans
      (map_zero e).symm)
    by_cases h : ((mb.2.card : ℕ) : ZMod 2) = i
    · have h0 : coneBulkCoefficient data c mb (e (E x)) = 0 :=
        hE c mb x (coneBulkCoefficient_eq_zero_of_mem_parity data e grading 𝒜 F hstruct hx c mb
          fun h' => hi (h.symm.trans h'))
      rw [hsum, map_sum, map_sum, Finset.sum_eq_single i
        (fun l _ hl => hcoef l c mb fun h' => hl (h'.symm.trans h))
        (fun hi' => absurd (Finset.mem_univ i) hi')] at h0
      exact h0
    · exact hcoef i c mb h
  rw [hsum, Finset.sum_eq_single p (fun i _ hi => hzero i hi)
    (fun hp => absurd (Finset.mem_univ p) hp)]
  exact SetLike.coe_mem _

end HodgeAtoms
