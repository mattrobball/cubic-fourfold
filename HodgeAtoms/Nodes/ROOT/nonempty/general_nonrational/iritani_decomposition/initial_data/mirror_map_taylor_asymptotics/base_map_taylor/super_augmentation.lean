module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.super_transfer
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkGenerator
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.RingTheory.MvPolynomial.Basic

public section

namespace HodgeAtoms

open scoped TensorProduct

/-- The constant term of an element of an exterior algebra is its coordinate at the empty set. -/
theorem exteriorAlgebra_basis_repr_empty {I M : Type*} [LinearOrder I] [AddCommGroup M]
    [Module ℂ M] (b : Module.Basis I ℂ M) (x : ExteriorAlgebra ℂ M) :
    b.ExteriorAlgebra.repr x ∅ = ExteriorAlgebra.algebraMapInv x := by
  have h : (Finsupp.lapply ∅ ∘ₗ b.ExteriorAlgebra.repr.toLinearMap) =
      (ExteriorAlgebra.algebraMapInv (R := ℂ) (M := M)).toLinearMap := by
    refine b.ExteriorAlgebra.ext fun s => ?_
    show b.ExteriorAlgebra.repr (b.ExteriorAlgebra s) ∅ =
      ExteriorAlgebra.algebraMapInv (b.ExteriorAlgebra s)
    rw [Module.Basis.repr_self, ExteriorAlgebra.basis_apply_ofCard (b := b) (s := s) rfl,
      ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply, map_list_prod]
    rcases s.eq_empty_or_nonempty with rfl | hs
    · rw [Finsupp.single_eq_same]
      exact List.prod_nil.symm
    · rw [Finsupp.single_eq_of_ne hs.ne_empty.symm]
      refine (List.prod_eq_zero ?_).symm
      refine List.mem_map.mpr ⟨_, List.mem_ofFn.mpr ⟨⟨0, Finset.card_pos.mpr hs⟩, rfl⟩, ?_⟩
      exact ExteriorAlgebra.lift_ι_apply ℂ _ _ _
  exact LinearMap.congr_fun h x

/-- Reading the constant term of a superpolynomial is an algebra map that vanishes on the
generators. -/
theorem bulkBasis_origin_exists {ι : Type*} (w : ι → ℤ) [LinearOrder {α : ι // Odd (w α)}] :
    ∃ ε : BulkSuperPolynomialAlgebra ℂ w →ₐ[ℂ] ℂ,
      (∀ x, ((MvPolynomial.basisMonomials {α : ι // Even (w α)} ℂ).tensorProduct
        (Finsupp.basisSingleOne (R := ℂ) (ι := {α : ι // Odd (w α)})).ExteriorAlgebra).repr x
          (0, ∅) = ε x) ∧
      ∀ j, ε (bulkGenerator ℂ w j) = 0 := by
  let ε : BulkSuperPolynomialAlgebra ℂ w →ₐ[ℂ] ℂ :=
    Algebra.TensorProduct.lift (MvPolynomial.aeval fun _ => 0) ExteriorAlgebra.algebraMapInv
      fun _ _ => Commute.all _ _
  refine ⟨ε, fun x => ?_, fun j => ?_⟩
  · induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, Finsupp.zero_apply]
    | tmul p ω =>
      rw [Module.Basis.tensorProduct_repr_tmul_apply, exteriorAlgebra_basis_repr_empty,
        MvPolynomial.basisMonomials_repr_apply]
      refine Eq.trans ?_ (Algebra.TensorProduct.lift_tmul _ _ _ p ω).symm
      rw [smul_eq_mul, mul_comm]
      congr 1
      exact (MvPolynomial.aeval_zero p).symm
    | add x y hx hy => rw [map_add, Finsupp.add_apply, hx, hy, map_add]
  · rw [bulkGenerator]
    split_ifs with h
    · refine (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans ?_
      rw [MvPolynomial.aeval_X, zero_mul]
    · refine (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans ?_
      refine (congrArg _ (ExteriorAlgebra.lift_ι_apply ℂ _ _ _)).trans (mul_zero _)

/-- **Substitution without constant term, at the origin.** If linear combinations of the
generators are substituted for the variables of a series, the coefficient at the trivial
monomial is the constant coefficient of the series. -/
theorem bulkSubstitution_origin {ι J V : Type*} (w : ι → ℤ) [LinearOrder {α : ι // Odd (w α)}]
    [LinearOrder J] [AddCommGroup V] [Module ℂ V] (c : J → ι → ℂ) (f : (J →₀ ℕ) → V) :
    ∑ᶠ m : J →₀ ℕ, ((MvPolynomial.basisMonomials {α : ι // Even (w α)} ℂ).tensorProduct
        (Finsupp.basisSingleOne (R := ℂ) (ι := {α : ι // Odd (w α)})).ExteriorAlgebra).repr
          (((m.toMultiset.sort (· ≤ ·)).map fun a =>
            ∑ᶠ α : ι, c a α • bulkGenerator ℂ w α).prod) (0, ∅) • f m = f 0 := by
  obtain ⟨ε, hε, hg⟩ := bulkBasis_origin_exists w
  have hs (a : J) : ε (∑ᶠ α : ι, c a α • bulkGenerator ℂ w α) = 0 :=
    finsum_induction (fun x => ε x = 0) (map_zero ε)
      (fun x y hx hy => by rw [map_add, hx, hy, add_zero])
      fun α => by rw [map_smul, hg, smul_zero]
  rw [finsum_eq_single _ 0 fun m hm => ?_]
  · rw [hε, map_zero, Multiset.sort_zero, List.map_nil, List.prod_nil, map_one, one_smul]
  · rw [hε, map_list_prod, List.map_map, List.prod_eq_zero, zero_smul]
    obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.mpr hm
    refine List.mem_map.mpr ⟨a, ?_, hs a⟩
    rw [Multiset.mem_sort, Finsupp.mem_toMultiset]
    exact ha

/-- A linear combination of the generators has no constant term. -/
theorem bulkGenerator_linear_origin {ι V : Type*} (w : ι → ℤ)
    [LinearOrder {α : ι // Odd (w α)}] [AddCommGroup V] [Module ℂ V] (κ : ι → V) :
    ∑ᶠ a : ι, ((MvPolynomial.basisMonomials {α : ι // Even (w α)} ℂ).tensorProduct
        (Finsupp.basisSingleOne (R := ℂ) (ι := {α : ι // Odd (w α)})).ExteriorAlgebra).repr
          (bulkGenerator ℂ w a) (0, ∅) • κ a = 0 := by
  obtain ⟨ε, hε, hg⟩ := bulkBasis_origin_exists w
  refine (finsum_congr fun a => ?_).trans finsum_zero
  rw [hε, hg, zero_smul]

end HodgeAtoms
