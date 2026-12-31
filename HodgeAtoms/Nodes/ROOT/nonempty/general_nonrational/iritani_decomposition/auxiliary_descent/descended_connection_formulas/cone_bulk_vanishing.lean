module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.connection_intertwiner_derivatives.coordinates_transport

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_dense_range
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.substitution_chain_rule.bulk_free_coordinates_dense.continuous_operations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_connection_formulas.curve_derivation_coordinates
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
import Mathlib.Tactic.NoncommRing

public section

open scoped TensorProduct

namespace HodgeAtoms

open BlowupCoefficientRings

set_option cleanup.letToHave false in
/-- The tensor product of the unit with itself is the unit. -/
private theorem tmul_one_one {R A B : Type*} [CommRing R] [Ring A] [Ring B]
    [Algebra R A] [Algebra R B] :
    ((1 : A) ⊗ₜ[R] (1 : B)) = 1 :=
  (Algebra.TensorProduct.includeRight_apply (1 : B)).symm.trans (map_one _)

set_option cleanup.letToHave false in
/-- A continuous linear map on the actual Laurent cone-and-bulk algebra that satisfies a
Leibniz-type product rule and kills the Laurent scalars, the curve coordinates and the bulk
generators vanishes identically. The images of the canonical generators of the completion are
dense in the coefficient algebra, and the coefficient algebra is Hausdorff, so a map killing
them is zero. -/
theorem laurentConeBulk_twisted_map_eq_zero
    {T : Type} [Ring T] [Algebra ℂ T] [τ : TopologicalSpace T]
    {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ}
    (degA : ℤ) (laur : LaurentGradedCompletionData ℂ 2 degA)
    (degC : C →+ ℤ) (wt : C →+ ℝ)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d)
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (hcoords : LaurentConeBulkCoordinatesOn degA laur C degC wt d data
      (AlgCat.of ℂ T) τ z a Q b)
    (s : laur.1 → T)
    (hs_eq : HEq s (laurentConeBulkScalar degA laur C degC wt d data))
    (P : T →ₗ[ℂ] T) (hP : Continuous P)
    (α β : T → T)
    (hmul : ∀ x y, P (x * y) = P x * α y + β x * P y)
    (hs : ∀ f : laur.1, P (s f) = 0)
    (hQ : ∀ c : C, P (Q c) = 0)
    (hb : ∀ k : {k : ℕ // 0 < k}, P (b k) = 0) :
    P = 0 := by
  classical
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  obtain ⟨e, he, hes, -, heQ, heb, hescal⟩ :=
    laurentConeBulk_coordinates_equiv degA laur C degC wt d data
      (AlgCat.of ℂ T) τ z a Q b hcoords s hs_eq
  obtain ⟨hT2, hDense⟩ := degreewiseCompletionDenseRange data.quotData
  letI : TopologicalSpace (degreewiseBulkCoordinateCompletion data.quotData) :=
    degreewiseCompletionTopology data.quotData
  letI : T2Space (degreewiseBulkCoordinateCompletion data.quotData) := hT2
  let eHomeo : (degreewiseBulkCoordinateCompletion data.quotData) ≃ₜ T :=
    { toEquiv := e.symm.toEquiv
      continuous_toFun := hes
      continuous_invFun := he }
  letI : T2Space T := eHomeo.t2Space
  let ψ := e.symm.toAlgHom.comp (degreewiseCompletionCanonicalMap data.quotData)
  have hall0 : ∀ f : laur.1, ψ ((f ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
      (1 : NatBulkSuperPolynomialAlgebra ℂ d)) = s f := by
    intro f
    have h := hescal f
    show e.symm (degreewiseCompletionCanonicalMap data.quotData _) = s f
    rw [← h]
    exact e.symm_apply_apply (s f)
  have hQ0 : ∀ c : C, ψ (((1 : laur.1) ⊗ₜ[ℂ] AddMonoidAlgebra.single c (1 : ℂ)) ⊗ₜ[ℂ]
      (1 : NatBulkSuperPolynomialAlgebra ℂ d)) = Q c := by
    intro c
    have h := heQ c
    show e.symm (degreewiseCompletionCanonicalMap data.quotData _) = Q c
    rw [← h]
    exact e.symm_apply_apply (Q c)
  have hb0 : ∀ k : {k : ℕ // 0 < k}, ψ (((1 : laur.1) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
      natBulkGenerator ℂ d k) = b k := by
    intro k
    have h := heb k
    show e.symm (degreewiseCompletionCanonicalMap data.quotData _) = b k
    rw [← h]
    exact e.symm_apply_apply (b k)
  have hP1 : P 1 = 0 := by
    have hs1 : s 1 = 1 := by
      have hX : ((1 : laur.1) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
          (1 : NatBulkSuperPolynomialAlgebra ℂ d) = 1 := by
        rw [tmul_one_one, tmul_one_one]
      have hψ1 : ψ 1 = 1 := by
        have c : ψ ((1 : laur.1) ⊗ₜ[ℂ] 1 ⊗ₜ[ℂ] 1) = 1 := by
          simpa using ψ.commutes (1 : ℂ)
        rwa [tmul_one_one, tmul_one_one] at c
      rw [← hall0 1, hX, hψ1]
    rw [← hs1]
    exact hs 1
  let Lgen : Set ((laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C) ⊗[ℂ]
      NatBulkSuperPolynomialAlgebra ℂ d) :=
    Set.range fun f : laur.1 =>
      ((f ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] (1 : NatBulkSuperPolynomialAlgebra ℂ d))
  let Cgen : Set ((laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C) ⊗[ℂ]
      NatBulkSuperPolynomialAlgebra ℂ d) :=
    Set.range fun c : C =>
      (((1 : laur.1) ⊗ₜ[ℂ] AddMonoidAlgebra.single c (1 : ℂ)) ⊗ₜ[ℂ]
        (1 : NatBulkSuperPolynomialAlgebra ℂ d))
  let Bgen : Set ((laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C) ⊗[ℂ]
      NatBulkSuperPolynomialAlgebra ℂ d) :=
    Set.range fun k : {k : ℕ // 0 < k} =>
      (((1 : laur.1) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] natBulkGenerator ℂ d k)
  let G : Set ((laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C) ⊗[ℂ]
      NatBulkSuperPolynomialAlgebra ℂ d) :=
    (Lgen ∪ Cgen) ∪ Bgen
  let adjoinG : Subalgebra ℂ ((laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C) ⊗[ℂ]
      NatBulkSuperPolynomialAlgebra ℂ d) := Algebra.adjoin ℂ G
  have hs_gen : ∀ f : laur.1, P (ψ ((f ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
      (1 : NatBulkSuperPolynomialAlgebra ℂ d))) = 0 := by
    intro f
    rw [hall0 f]
    exact hs f
  have hQ_gen : ∀ c : C, P (ψ (((1 : laur.1) ⊗ₜ[ℂ]
      AddMonoidAlgebra.single c (1 : ℂ)) ⊗ₜ[ℂ] (1 : NatBulkSuperPolynomialAlgebra ℂ d))) = 0 := by
    intro c
    rw [hQ0 c]
    exact hQ c
  have hb_gen : ∀ k : {k : ℕ // 0 < k}, P (ψ (((1 : laur.1) ⊗ₜ[ℂ]
      (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] natBulkGenerator ℂ d k)) = 0 := by
    intro k
    rw [hb0 k]
    exact hb k
  have hkill : ∀ p ∈ adjoinG, P (ψ p) = 0 := by
    intro p hp
    induction hp using Algebra.adjoin_induction with
    | mem x hx =>
        rcases hx with (hx | hx) | hx
        · obtain ⟨f, rfl⟩ := hx
          exact hs_gen f
        · obtain ⟨c, rfl⟩ := hx
          exact hQ_gen c
        · obtain ⟨k, rfl⟩ := hx
          exact hb_gen k
    | algebraMap r =>
        rw [ψ.commutes r, Algebra.algebraMap_eq_smul_one, map_smul, hP1, smul_zero]
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
    | mul x y _ _ hx hy =>
        rw [map_mul, hmul (ψ x) (ψ y), hx, hy, zero_mul, mul_zero, add_zero]
  have hflat_even : ∀ mp : MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ,
      (1 : laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C) ⊗ₜ[ℂ]
        (mp ⊗ₜ[ℂ] (1 : ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ))) ∈
        adjoinG := by
    intro mp
    have hmem : ∀ e : {a : {n : ℕ // 0 < n} // Even (d a)},
        (1 : laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C) ⊗ₜ[ℂ]
          ((MvPolynomial.X e : MvPolynomial _ ℂ) ⊗ₜ[ℂ]
            (1 : ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ))) ∈
          adjoinG := by
      intro e
      have h1 : natBulkGenerator ℂ d e.1 =
          MvPolynomial.X e ⊗ₜ[ℂ]
            (1 : ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ)) :=
        natBulkGenerator_of_even ℂ d e.1 e.2
      rw [← h1]
      exact Algebra.subset_adjoin (Or.inr (Set.mem_range_self e.1))
    have hm : mp ∈ Algebra.adjoin ℂ
        (Set.range (MvPolynomial.X : {a : {n : ℕ // 0 < n} // Even (d a)} →
          MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ)) := by
      rw [MvPolynomial.adjoin_range_X]
      exact Algebra.mem_top
    induction hm using Algebra.adjoin_induction with
    | mem x hx =>
        obtain ⟨e, rfl⟩ := hx
        exact hmem e
    | algebraMap r =>
        rw [Algebra.algebraMap_eq_smul_one,
          ← TensorProduct.smul_tmul' (R := ℂ) r
            (1 : MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ)
            (1 : ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ)),
          TensorProduct.tmul_smul, tmul_one_one, tmul_one_one]
        exact adjoinG.smul_mem (one_mem _) r
    | add x y _ _ hx hy =>
        rw [TensorProduct.add_tmul, TensorProduct.tmul_add]
        exact adjoinG.add_mem hx hy
    | mul x y _ _ hx hy =>
        have hxy : (x * y) ⊗ₜ[ℂ] (1 : ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ)) =
            (x ⊗ₜ[ℂ] (1 : ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ))) *
              (y ⊗ₜ[ℂ] (1 : ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ))) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        have h1 : ((1 : laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C) ⊗ₜ[ℂ]
              (x ⊗ₜ[ℂ] (1 : ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ)))) *
            ((1 : laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C) ⊗ₜ[ℂ]
              (y ⊗ₜ[ℂ] (1 : ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ)))) =
            (1 : laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C) ⊗ₜ[ℂ]
              ((x ⊗ₜ[ℂ] (1 : ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ))) *
                (y ⊗ₜ[ℂ] (1 : ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ)))) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        rw [hxy, ← h1]
        exact adjoinG.mul_mem hx hy
  have hflat_odd : ∀ ex : ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ),
      (1 : laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C) ⊗ₜ[ℂ]
        ((1 : MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ) ⊗ₜ[ℂ] ex) ∈
        adjoinG := by
    intro ex
    have hmem : ∀ o : {a : {n : ℕ // 0 < n} // Odd (d a)},
        (1 : laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C) ⊗ₜ[ℂ]
          ((1 : MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ) ⊗ₜ[ℂ]
            ExteriorAlgebra.ι ℂ (Finsupp.single o (1 : ℂ))) ∈
          adjoinG := by
      intro o
      have h1 : natBulkGenerator ℂ d o.1 =
          (1 : MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ) ⊗ₜ[ℂ]
            ExteriorAlgebra.ι ℂ (Finsupp.single ⟨o.1, o.2⟩ (1 : ℂ)) :=
        natBulkGenerator_of_odd ℂ d o.1 o.2
      rw [← h1]
      exact Algebra.subset_adjoin (Or.inr (Set.mem_range_self o.1))
    have hι : ∀ v : ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ),
        (1 : laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C) ⊗ₜ[ℂ]
          ((1 : MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ) ⊗ₜ[ℂ] ExteriorAlgebra.ι ℂ v) ∈
          adjoinG := by
      intro v
      induction v using Finsupp.induction_linear with
      | zero =>
          rw [map_zero, TensorProduct.tmul_zero, TensorProduct.tmul_zero]
          exact adjoinG.zero_mem
      | add v w hv hw =>
          rw [map_add, TensorProduct.tmul_add, TensorProduct.tmul_add]
          exact adjoinG.add_mem hv hw
      | single o r =>
          have h1 : Finsupp.single o r = r • Finsupp.single o (1 : ℂ) := by
            rw [Finsupp.smul_single, smul_eq_mul, mul_one]
          rw [h1, map_smul, TensorProduct.tmul_smul, TensorProduct.tmul_smul]
          exact adjoinG.smul_mem (hmem o) r
    have hm : ex ∈ Algebra.adjoin ℂ (Set.range (ExteriorAlgebra.ι ℂ :
        ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ) →ₗ[ℂ] _)) := by
      rw [CliffordAlgebra.adjoin_range_ι]
      exact Algebra.mem_top
    induction hm using Algebra.adjoin_induction with
    | mem x hx =>
        obtain ⟨v, rfl⟩ := hx
        exact hι v
    | algebraMap r =>
        rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, tmul_one_one,
          TensorProduct.tmul_smul, tmul_one_one]
        exact adjoinG.smul_mem (one_mem _) r
    | add x y _ _ hx hy =>
        rw [TensorProduct.tmul_add, TensorProduct.tmul_add]
        exact adjoinG.add_mem hx hy
    | mul x y _ _ hx hy =>
        have hxy : (1 : MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ) ⊗ₜ[ℂ] (x * y) =
            ((1 : MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ) ⊗ₜ[ℂ] x) * ((1 : MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ) ⊗ₜ[ℂ] y) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        have h1 : ((1 : laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C) ⊗ₜ[ℂ]
              ((1 : MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ) ⊗ₜ[ℂ] x)) *
            ((1 : laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C) ⊗ₜ[ℂ]
              ((1 : MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ) ⊗ₜ[ℂ] y)) =
            (1 : laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C) ⊗ₜ[ℂ]
              (((1 : MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ) ⊗ₜ[ℂ] x) * ((1 : MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ) ⊗ₜ[ℂ] y)) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        rw [hxy, ← h1]
        exact adjoinG.mul_mem hx hy
  have hcurve_laur : ∀ f : laur.1,
      (f ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] (1 : NatBulkSuperPolynomialAlgebra ℂ d) ∈
        adjoinG := fun f =>
    Algebra.subset_adjoin (Or.inl (Or.inl (Set.mem_range_self f)))
  have hcurve_mono : ∀ m : AddMonoidAlgebra ℂ C,
      ((1 : laur.1) ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] (1 : NatBulkSuperPolynomialAlgebra ℂ d) ∈
        adjoinG := by
    intro m
    induction m using AddMonoidAlgebra.induction_linear with
    | zero =>
        rw [TensorProduct.tmul_zero, TensorProduct.zero_tmul]
        exact adjoinG.zero_mem
    | add x y hx hy =>
        rw [TensorProduct.tmul_add, TensorProduct.add_tmul]
        exact adjoinG.add_mem hx hy
    | single c r =>
        have h1 : AddMonoidAlgebra.single c r = r • AddMonoidAlgebra.single c (1 : ℂ) := by
          rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        rw [h1, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul' (R := ℂ) r _ _]
        exact adjoinG.smul_mem
          (Algebra.subset_adjoin (Or.inl (Or.inr (Set.mem_range_self c)))) r
  have hcurve : ∀ q : laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C,
      q ⊗ₜ[ℂ] (1 : NatBulkSuperPolynomialAlgebra ℂ d) ∈ adjoinG := by
    intro q
    induction q using TensorProduct.inductionOn with
    | add x y hx hy =>
        rw [TensorProduct.add_tmul]
        exact adjoinG.add_mem hx hy
    | tmul f m =>
        have hq : (f ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) * ((1 : laur.1) ⊗ₜ[ℂ] m) =
            f ⊗ₜ[ℂ] m := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        have h2 : (((f ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
            (1 : NatBulkSuperPolynomialAlgebra ℂ d)) *
            (((1 : laur.1) ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] (1 : NatBulkSuperPolynomialAlgebra ℂ d))) =
            ((f ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) * ((1 : laur.1) ⊗ₜ[ℂ] m)) ⊗ₜ[ℂ]
              (1 : NatBulkSuperPolynomialAlgebra ℂ d) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        rw [← hq, ← h2]
        exact adjoinG.mul_mem (hcurve_laur f) (hcurve_mono m)
  have hbulk : ∀ b : NatBulkSuperPolynomialAlgebra ℂ d,
      (1 : laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C) ⊗ₜ[ℂ] b ∈ adjoinG := by
    intro b
    induction b using TensorProduct.inductionOn with
    | add x y hx hy =>
        rw [TensorProduct.tmul_add]
        exact adjoinG.add_mem hx hy
    | tmul mp ex =>
        have hxy : mp ⊗ₜ[ℂ] ex =
            (mp ⊗ₜ[ℂ] (1 : ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ))) *
              ((1 : MvPolynomial _ ℂ) ⊗ₜ[ℂ] ex) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        have h1 : ((1 : laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C) ⊗ₜ[ℂ]
              (mp ⊗ₜ[ℂ] (1 : ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ)))) *
            ((1 : laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C) ⊗ₜ[ℂ]
              ((1 : MvPolynomial _ ℂ) ⊗ₜ[ℂ] ex)) =
            (1 : laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C) ⊗ₜ[ℂ]
              ((mp ⊗ₜ[ℂ] (1 : ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ))) *
                ((1 : MvPolynomial _ ℂ) ⊗ₜ[ℂ] ex)) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        rw [hxy, ← h1]
        exact adjoinG.mul_mem (hflat_even mp) (hflat_odd ex)
  have hadj_top : adjoinG = ⊤ := by
    rw [eq_top_iff]
    intro p hp
    clear hp
    induction p using TensorProduct.inductionOn with
    | add x y hx hy => exact adjoinG.add_mem hx hy
    | tmul q b =>
        have h1 : (q ⊗ₜ[ℂ] (1 : NatBulkSuperPolynomialAlgebra ℂ d)) *
            ((1 : laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C) ⊗ₜ[ℂ] b) = q ⊗ₜ[ℂ] b := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        rw [← h1]
        exact adjoinG.mul_mem (hcurve q) (hbulk b)
  have hall : ∀ p : (laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C) ⊗[ℂ]
      NatBulkSuperPolynomialAlgebra ℂ d,
      P (ψ p) = 0 := by
    intro p
    apply hkill p
    rw [hadj_top]
    exact Algebra.mem_top
  have htarget : Continuous fun y : degreewiseBulkCoordinateCompletion data.quotData =>
      P (e.symm y) :=
    hP.comp hes
  have hconst : Continuous fun _ : degreewiseBulkCoordinateCompletion data.quotData => (0 : T) :=
    continuous_const
  have heq : Set.EqOn (fun y => P (e.symm y)) (fun _ => 0)
      (Set.range (degreewiseCompletionCanonicalMap data.quotData)) := by
    rintro y ⟨p, rfl⟩
    show P (e.symm (degreewiseCompletionCanonicalMap data.quotData p)) = 0
    exact hall p
  have h0 : (fun y => P (e.symm y)) = fun _ => 0 :=
    Continuous.ext_on hDense htarget hconst heq
  have hx : ∀ x : T, P x = 0 := by
    intro x
    have hxt := congrFun h0 (e x)
    rwa [e.symm_apply_apply] at hxt
  exact LinearMap.ext fun x => hx x

set_option cleanup.letToHave false in
/-- The odd-coordinate parity involution commutes with every weight-zero curve derivation:
the defect satisfies the twisted product rule and kills the infinitesimal generators, so it
vanishes on the whole actual completion algebra. -/
theorem parity_curveDerivation_comm
    {T : Type} [Ring T] [Algebra ℂ T] [τ : TopologicalSpace T]
    {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ}
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b) (χ : C →+ ℂ) (x : T) :
    ops.parity (ops.curveDerivation χ 0 x) = ops.curveDerivation χ 0 (ops.parity x) := by
  classical
  obtain ⟨degA, -, laur, -, degC, wt, -, data, -, s_map, cfun, hc_eq, hcoords,
    hs_s, -, hPar, -, -, hcurveclause⟩ := ops.actual
  have hPar' : ∀ f : laur.1, ops.parity (s_map f) = s_map f := fun f => hPar f
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  obtain ⟨e, he, hes, -, -, -, hescal⟩ :=
    laurentConeBulk_coordinates_equiv degA laur C degC wt d data
      (AlgCat.of ℂ T) τ z a Q b hcoords s_map hs_s
  have hcOps := degreewiseCompletionContinuousOperations data.quotData hcoords.1 hcoords.2.1
  haveI : ContinuousAdd T := hcOps.1
  haveI : ContinuousConstSMul ℂ T := hcOps.2
  haveI : ContinuousSub T :=
    ⟨by
      have h : Continuous fun p : T × T => p.1 + (-1 : ℂ) • p.2 :=
        continuous_add.comp
          (continuous_fst.prodMk ((ContinuousConstSMul.continuous_const_smul (-1 : ℂ)).comp
            continuous_snd))
      simpa only [sub_eq_add_neg, neg_one_smul] using h⟩
  have hDscal : ∀ f : laur.1, ops.curveDerivation χ 0 (s_map f) = 0 := by
    intro f
    obtain ⟨f', hf', h⟩ := hcurveclause χ 0 f
    have hcoeff : ∀ (j : ℕ) (k : ℤ) (g : laur.1), cfun j k g =
        (LaurentGradedCompletionData.presentation laur).coefficient j k g :=
      fun j k g => congrFun (congrFun (congrFun hc_eq j) k) g
    have hf0 : f' = 0 := by
      apply LaurentCompletionPresentation.eq_zero_of_coefficient
        (LaurentGradedCompletionData.presentation laur) f'
      intro j k
      rw [← hcoeff, hf' j k, mul_zero, zero_mul]
    have hs0 : s_map 0 = 0 := by
      apply e.injective
      have h0 := hescal 0
      rw [TensorProduct.zero_tmul, TensorProduct.zero_tmul,
        map_zero (degreewiseCompletionCanonicalMap data.quotData)] at h0
      exact h0.trans (map_zero e).symm
    rw [h, hf0, hs0]
  set P := ops.parity.toLinearMap.comp (ops.curveDerivation χ 0) -
    (ops.curveDerivation χ 0).comp ops.parity.toLinearMap with hPdef
  have hP : Continuous P := by
    have h1 : Continuous fun y => ops.parity (ops.curveDerivation χ 0 y) :=
      ops.parity_continuous.comp (ops.curveDerivation_continuous χ 0)
    have h2 : Continuous fun y => ops.curveDerivation χ 0 (ops.parity y) :=
      (ops.curveDerivation_continuous χ 0).comp ops.parity_continuous
    exact Continuous.sub h1 h2
  have hmul : ∀ x y, P (x * y) = P x * (fun y => ops.parity y) y +
      (fun x => ops.parity x) x * P y := by
    intro x y
    have hDmul : ops.curveDerivation χ 0 (x * y) =
        ops.curveDerivation χ 0 x * y + x * ops.curveDerivation χ 0 y :=
      ops.curveDerivation_mul χ 0 x y
    have hpmul : ops.parity (x * y) = ops.parity x * ops.parity y := map_mul ops.parity x y
    show ops.parity (ops.curveDerivation χ 0 (x * y)) -
        ops.curveDerivation χ 0 (ops.parity (x * y)) =
      (ops.parity (ops.curveDerivation χ 0 x) - ops.curveDerivation χ 0 (ops.parity x)) *
          ops.parity y + ops.parity x *
        (ops.parity (ops.curveDerivation χ 0 y) - ops.curveDerivation χ 0 (ops.parity y))
    rw [hDmul, map_add, map_mul ops.parity, map_mul ops.parity, hpmul,
      ops.curveDerivation_mul χ 0 (ops.parity x) (ops.parity y)]
    noncomm_ring
  have hs : ∀ f : laur.1, P (s_map f) = 0 := by
    intro f
    show ops.parity (ops.curveDerivation χ 0 (s_map f)) -
        ops.curveDerivation χ 0 (ops.parity (s_map f)) = 0
    rw [hDscal f, map_zero, hPar' f, hDscal f, sub_zero]
  have hQ : ∀ c : C, P (Q c) = 0 := by
    intro c
    show ops.parity (ops.curveDerivation χ 0 (Q c)) -
        ops.curveDerivation χ 0 (ops.parity (Q c)) = 0
    rw [ops.curveDerivation_Q χ 0 c, ops.parity_Q c, ops.curveDerivation_Q χ 0 c,
      map_smul, ops.parity_Q c, sub_self]
  have hB : ∀ k : {k : ℕ // 0 < k}, P (b k) = 0 := by
    intro k
    show ops.parity (ops.curveDerivation χ 0 (b k)) -
        ops.curveDerivation χ 0 (ops.parity (b k)) = 0
    rw [ops.curveDerivation_b χ 0 k, map_zero, ops.parity_b k, map_smul,
      ops.curveDerivation_b χ 0 k, smul_zero, sub_zero]
  have hP0 := laurentConeBulk_twisted_map_eq_zero degA laur degC wt data hcoords s_map hs_s
    P hP (fun y => ops.parity y) (fun y => ops.parity y) hmul hs hQ hB
  have hx : ops.parity (ops.curveDerivation χ 0 x) -
      ops.curveDerivation χ 0 (ops.parity x) = 0 := by
    have h2 : P x = 0 := by rw [hP0]; rfl
    exact h2
  exact sub_eq_zero.mp hx

set_option cleanup.letToHave false in
/-- Every bulk derivative commutes with every weight-zero curve derivation. The odd part of the
parity twist contributes only the term involving the parity defect, which vanishes because
parity commutes with the weight-zero derivations. -/
theorem bulkDerivative_curveDerivation_comm
    {T : Type} [Ring T] [Algebra ℂ T] [τ : TopologicalSpace T]
    {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ}
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b) (χ : C →+ ℂ)
    (k : {k : ℕ // 0 < k}) (x : T) :
    ops.bulkDerivative k (ops.curveDerivation χ 0 x) =
      ops.curveDerivation χ 0 (ops.bulkDerivative k x) := by
  classical
  obtain ⟨degA, -, laur, -, degC, wt, -, data, -, s_map, cfun, hc_eq, hcoords,
    hs_s, -, -, -, hBulkclause, hcurveclause⟩ := ops.actual
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  obtain ⟨e, -, -, -, -, -, hescal⟩ :=
    laurentConeBulk_coordinates_equiv degA laur C degC wt d data
      (AlgCat.of ℂ T) τ z a Q b hcoords s_map hs_s
  have hcOps := degreewiseCompletionContinuousOperations data.quotData hcoords.1 hcoords.2.1
  haveI : ContinuousAdd T := hcOps.1
  haveI : ContinuousConstSMul ℂ T := hcOps.2
  haveI : ContinuousSub T :=
    ⟨by
      have h : Continuous fun p : T × T => p.1 + (-1 : ℂ) • p.2 :=
        continuous_add.comp
          (continuous_fst.prodMk ((ContinuousConstSMul.continuous_const_smul (-1 : ℂ)).comp
            continuous_snd))
      simpa only [sub_eq_add_neg, neg_one_smul] using h⟩
  have hDscal : ∀ f : laur.1, ops.curveDerivation χ 0 (s_map f) = 0 := by
    intro f
    obtain ⟨f', hf', h⟩ := hcurveclause χ 0 f
    have hcoeff : ∀ (j : ℕ) (k : ℤ) (g : laur.1), cfun j k g =
        (LaurentGradedCompletionData.presentation laur).coefficient j k g :=
      fun j k g => congrFun (congrFun (congrFun hc_eq j) k) g
    have hf0 : f' = 0 := by
      apply LaurentCompletionPresentation.eq_zero_of_coefficient
        (LaurentGradedCompletionData.presentation laur) f'
      intro j k
      rw [← hcoeff, hf' j k, mul_zero, zero_mul]
    have hs0 : s_map 0 = 0 := by
      apply e.injective
      have h0 := hescal 0
      rw [TensorProduct.zero_tmul, TensorProduct.zero_tmul,
        map_zero (degreewiseCompletionCanonicalMap data.quotData)] at h0
      exact h0.trans (map_zero e).symm
    rw [h, hf0, hs0]
  set σ : T → T := fun y => if Odd (d k) then ops.parity y else y with hσdef
  set P := (ops.bulkDerivative k).comp (ops.curveDerivation χ 0) -
    (ops.curveDerivation χ 0).comp (ops.bulkDerivative k) with hPdef
  have hP : Continuous P := by
    have h1 : Continuous fun y => ops.bulkDerivative k (ops.curveDerivation χ 0 y) :=
      (ops.bulkDerivative_continuous k).comp (ops.curveDerivation_continuous χ 0)
    have h2 : Continuous fun y => ops.curveDerivation χ 0 (ops.bulkDerivative k y) :=
      (ops.curveDerivation_continuous χ 0).comp (ops.bulkDerivative_continuous k)
    exact Continuous.sub h1 h2
  have hmul : ∀ x y, P (x * y) = P x * (fun y => y) y + σ x * P y := by
    intro x y
    have hDx : ops.curveDerivation χ 0 (x * y) =
        ops.curveDerivation χ 0 x * y + x * ops.curveDerivation χ 0 y :=
      ops.curveDerivation_mul χ 0 x y
    have hpmul : ops.bulkDerivative k (x * y) =
        ops.bulkDerivative k x * y + (if Odd (d k) then ops.parity x else x) *
          ops.bulkDerivative k y := ops.bulkDerivative_mul k x y
    have hε : ∀ u, ops.curveDerivation χ 0 (if Odd (d k) then ops.parity u else u) =
        if Odd (d k) then ops.curveDerivation χ 0 (ops.parity u) else
          ops.curveDerivation χ 0 u := by
      intro u
      by_cases h : Odd (d k) <;> simp [h]
    have hσD : (if Odd (d k) then ops.parity (ops.curveDerivation χ 0 x)
        else ops.curveDerivation χ 0 x) =
        (if Odd (d k) then ops.curveDerivation χ 0 (ops.parity x)
        else ops.curveDerivation χ 0 x) := by
      by_cases h : Odd (d k)
      · rw [if_pos h, if_pos h]
        exact parity_curveDerivation_comm ops χ x
      · rw [if_neg h, if_neg h]
    show ops.bulkDerivative k (ops.curveDerivation χ 0 (x * y)) -
        ops.curveDerivation χ 0 (ops.bulkDerivative k (x * y)) =
      (ops.bulkDerivative k (ops.curveDerivation χ 0 x) -
        ops.curveDerivation χ 0 (ops.bulkDerivative k x)) * y +
      (if Odd (d k) then ops.parity x else x) *
        (ops.bulkDerivative k (ops.curveDerivation χ 0 y) -
          ops.curveDerivation χ 0 (ops.bulkDerivative k y))
    rw [hDx, map_add, ops.bulkDerivative_mul k _ y, ops.bulkDerivative_mul k x _, hpmul,
      map_add, ops.curveDerivation_mul χ 0 _ y, ops.curveDerivation_mul χ 0 _ _, hε x, hσD]
    noncomm_ring
  have hs : ∀ f : laur.1, P (s_map f) = 0 := by
    intro f
    show ops.bulkDerivative k (ops.curveDerivation χ 0 (s_map f)) -
        ops.curveDerivation χ 0 (ops.bulkDerivative k (s_map f)) = 0
    rw [hDscal f, map_zero, hBulkclause k f, map_zero, sub_zero]
  have hQ : ∀ c : C, P (Q c) = 0 := by
    intro c
    show ops.bulkDerivative k (ops.curveDerivation χ 0 (Q c)) -
        ops.curveDerivation χ 0 (ops.bulkDerivative k (Q c)) = 0
    rw [ops.curveDerivation_Q χ 0 c, map_smul, ops.bulkDerivative_Q, smul_zero,
      map_zero, sub_zero]
  have hB : ∀ l : {k : ℕ // 0 < k}, P (b l) = 0 := by
    intro l
    show ops.bulkDerivative k (ops.curveDerivation χ 0 (b l)) -
        ops.curveDerivation χ 0 (ops.bulkDerivative k (b l)) = 0
    rw [ops.curveDerivation_b χ 0 l, map_zero, ops.bulkDerivative_b]
    by_cases h : k = l
    · rw [if_pos h, curveDerivation_one, sub_zero]
    · rw [if_neg h, map_zero, sub_zero]
  have hP0 := laurentConeBulk_twisted_map_eq_zero degA laur degC wt data hcoords s_map hs_s
    P hP (fun y => y) σ hmul hs hQ hB
  have hx : ops.bulkDerivative k (ops.curveDerivation χ 0 x) -
      ops.curveDerivation χ 0 (ops.bulkDerivative k x) = 0 := by
    have h2 : P x = 0 := by rw [hP0]; rfl
    exact h2
  exact sub_eq_zero.mp hx

end HodgeAtoms
