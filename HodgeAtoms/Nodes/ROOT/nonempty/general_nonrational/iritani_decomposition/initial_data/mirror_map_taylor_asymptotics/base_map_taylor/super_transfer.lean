module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.super_poly_series_coeff_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkGenerator
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Complex.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.super_exponent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.super_poly_series_coeff_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness.api
import TauCeti.RingTheory.MvPolynomial.Basic

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- The coordinates of an element of the bulk superpolynomial algebra in the basis of
monomials: extract the coefficient of the even monomial, then take the exterior coordinate. -/
theorem bulkBasis_repr_apply {ι K : Type*} (w : ι → ℤ)
    (bΩ : Module.Basis K ℂ (ExteriorAlgebra ℂ ({α : ι // Odd (w α)} →₀ ℂ)))
    (x : BulkSuperPolynomialAlgebra ℂ w) (e : {α : ι // Even (w α)} →₀ ℕ) (j : K) :
    ((MvPolynomial.basisMonomials {α : ι // Even (w α)} ℂ).tensorProduct bΩ).repr x (e, j) =
      bΩ.repr (TensorProduct.lid ℂ (ExteriorAlgebra ℂ ({α : ι // Odd (w α)} →₀ ℂ))
        ((MvPolynomial.lcoeff ℂ e).rTensor
          (ExteriorAlgebra ℂ ({α : ι // Odd (w α)} →₀ ℂ)) x)) j := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul p ω =>
    rw [Module.Basis.tensorProduct_repr_tmul_apply, LinearMap.rTensor_tmul,
      TensorProduct.lid_tmul, map_smul, Finsupp.smul_apply,
      MvPolynomial.basisMonomials_repr_apply, MvPolynomial.lcoeff_apply, smul_eq_mul,
      smul_eq_mul, mul_comm]
  | add x y hx hy =>
    rw [map_add, Finsupp.add_apply, hx, hy, map_add, map_add, map_add, Finsupp.add_apply]

/-- The empty wedge product is the unit in the monomial basis of an exterior algebra. -/
theorem exteriorAlgebra_basis_repr_one {I M : Type*} [LinearOrder I] [AddCommGroup M]
    [Module ℂ M] (b : Module.Basis I ℂ M) : b.ExteriorAlgebra.repr 1 ∅ = 1 := by
  have h : b.ExteriorAlgebra ∅ = 1 := by
    rw [ExteriorAlgebra.basis_apply_ofCard (b := b) (s := (∅ : Finset I)) (n := 0)
      Finset.card_empty]
    exact ExteriorAlgebra.ιMulti_zero_apply _
  rw [← h, Module.Basis.repr_self, Finsupp.single_eq_same]

/-- The constant coefficient in the polynomial variable of the linear series
`∑ κ_α ϑ^α`: its coordinate at a monomial is the sum of the vectors `κ_α` weighted by the
coordinates of the generators `ϑ^α`. -/
theorem superPolySeriesCoeffMap_linear_repr {ι : Type*} [Finite ι] (w : ι → ℤ)
    {V K : Type*} [AddCommGroup V] [Module ℂ V]
    (bΩ : Module.Basis K ℂ (ExteriorAlgebra ℂ ({α : ι // Odd (w α)} →₀ ℂ)))
    (O : K → ExteriorAlgebra ℂ ({α : ι // Odd (w α)} →₀ ℂ) →ₗ[ℂ] ℂ)
    (hO : ∀ j ω, O j ω = bΩ.repr ω j)
    (κ : ι → V) (e : {α : ι // Even (w α)} →₀ ℕ) (j : K) :
    TensorProduct.rid ℂ V ((O j).lTensor V (superPolySeriesCoeffMap ℂ V w 0 e
      ((∑ᶠ α : {α : ι // Even (w α)}, κ α.val ⊗ₜ[ℂ]
        ((MvPowerSeries.X α : MvPowerSeries {α : ι // Even (w α)} (Polynomial ℂ)) ⊗ₜ[ℂ]
          (1 : ExteriorAlgebra ℂ ({α : ι // Odd (w α)} →₀ ℂ)))) +
      (∑ᶠ β : {α : ι // Odd (w α)}, κ β.val ⊗ₜ[ℂ]
        ((1 : MvPowerSeries {α : ι // Even (w α)} (Polynomial ℂ)) ⊗ₜ[ℂ]
          (ExteriorAlgebra.ι ℂ (Finsupp.single β 1))))))) =
      ∑ᶠ a : ι, ((MvPolynomial.basisMonomials {α : ι // Even (w α)} ℂ).tensorProduct bΩ).repr
        (bulkGenerator ℂ w a) (e, j) • κ a := by
  classical
  haveI : Fintype ι := Fintype.ofFinite ι
  let G : V ⊗[ℂ] (MvPowerSeries {α : ι // Even (w α)} (Polynomial ℂ) ⊗[ℂ]
      ExteriorAlgebra ℂ ({α : ι // Odd (w α)} →₀ ℂ)) →ₗ[ℂ] V :=
    (TensorProduct.rid ℂ V).toLinearMap.comp
      (((O j).lTensor V).comp (superPolySeriesCoeffMap ℂ V w 0 e))
  have hG (v : V) (f : MvPowerSeries {α : ι // Even (w α)} (Polynomial ℂ))
      (ω : ExteriorAlgebra ℂ ({α : ι // Odd (w α)} →₀ ℂ)) :
      G (v ⊗ₜ[ℂ] (f ⊗ₜ[ℂ] ω)) = (((MvPowerSeries.coeff e f).coeff 0) * bΩ.repr ω j) • v := by
    simp only [G, LinearMap.comp_apply, superPolySeriesCoeffMap_tmul, LinearMap.lTensor_tmul,
      LinearEquiv.coe_coe, TensorProduct.rid_tmul, map_smul, hO, Finsupp.smul_apply, smul_eq_mul]
  have hE (α : {α : ι // Even (w α)}) :
      ((MvPolynomial.basisMonomials {α : ι // Even (w α)} ℂ).tensorProduct bΩ).repr
        (bulkGenerator ℂ w α.val) (e, j) =
      ((MvPowerSeries.coeff e (MvPowerSeries.X α :
        MvPowerSeries {α : ι // Even (w α)} (Polynomial ℂ))).coeff 0) * bΩ.repr 1 j := by
    rw [bulkGenerator_def, dif_pos α.2, Module.Basis.tensorProduct_repr_tmul_apply,
      MvPolynomial.basisMonomials_repr_apply, MvPolynomial.coeff_X, MvPowerSeries.coeff_X,
      smul_eq_mul, mul_comm]
    congr 1
    by_cases h : e = Finsupp.single α 1
    · rw [ite_eq_left h, ite_eq_left h.symm, Polynomial.coeff_one_zero]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), Polynomial.coeff_zero]
  have hD (β : {α : ι // Odd (w α)}) :
      ((MvPolynomial.basisMonomials {α : ι // Even (w α)} ℂ).tensorProduct bΩ).repr
        (bulkGenerator ℂ w β.val) (e, j) =
      ((MvPowerSeries.coeff e (1 :
        MvPowerSeries {α : ι // Even (w α)} (Polynomial ℂ))).coeff 0) *
          bΩ.repr (ExteriorAlgebra.ι ℂ (Finsupp.single β 1)) j := by
    rw [bulkGenerator_def, dif_neg (Int.not_even_iff_odd.mpr β.2),
      Module.Basis.tensorProduct_repr_tmul_apply,
      MvPolynomial.basisMonomials_repr_apply, MvPolynomial.coeff_one, MvPowerSeries.coeff_one,
      smul_eq_mul, mul_comm]
    congr 1
    by_cases h : e = 0
    · rw [ite_eq_left h, ite_eq_left h.symm, Polynomial.coeff_one_zero]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), Polynomial.coeff_zero]
  change G _ = _
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_add,
    map_sum, map_sum, ← Fintype.sum_subtype_add_sum_subtype (fun a : ι => Even (w a))]
  congr 1
  · exact Finset.sum_congr rfl fun α _ => by rw [hG, hE]
  · refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun a => Int.not_even_iff_odd.symm) _ _
      fun β => ?_
    rw [hG]
    exact congrArg (· • κ β.val) (hD β).symm

/-- **Passage to supercommuting power series.** Let `t₀` be a series in even variables with
values in `V ⊗ Λ(odd variables)` whose coefficients are finite sums of pure tensors
`p k m ⊗ [ϑ^e] x_m`. Then there is a unique `V`-valued supercommuting power series whose
coefficient at `q^k` and a monomial `ν` is `∑ (coordinate of x_m at ν) p k m`; its constant
part in `q` and its first coefficient are those of `t₀`. -/
theorem superMvPowerSeries_of_evenSeries {ι : Type*} [Finite ι] (w : ι → ℤ)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (bΩ : Module.Basis (Finset {α : ι // Odd (w α)}) ℂ
      (ExteriorAlgebra ℂ ({α : ι // Odd (w α)} →₀ ℂ)))
    (expo : ({α : ι // Even (w α)} →₀ ℕ) × Finset {α : ι // Odd (w α)} → ι →₀ ℕ)
    (hexpo : ∀ ν, expo ν = (ν.1.sum fun α n => Finsupp.single α.val n) +
      (ν.2.sum fun β => Finsupp.single β.val 1))
    (F : ℕ → ({α : ι // Even (w α)} →₀ ℕ) × Finset {α : ι // Odd (w α)} →
      TauCeti.SuperMvPowerSeries (fun α => (w α : ZMod 2))
        (AlgHom.id ℂ (Polynomial ℂ) : Polynomial ℂ →ₐ[ℂ] Polynomial ℂ) →ₗ[ℂ] ℂ)
    (hF : ∀ k ν s, F k ν s = (s.coeff (expo ν)).coeff k)
    {M : Type*} (x : M → BulkSuperPolynomialAlgebra ℂ w) (p : ℕ → M → V) (κ : ι → V) (z : V)
    (term : ℕ → ({α : ι // Even (w α)} →₀ ℕ) → M →
      V ⊗[ℂ] ExteriorAlgebra ℂ ({α : ι // Odd (w α)} →₀ ℂ))
    (hterm : ∀ k e m, term k e m = p k m ⊗ₜ[ℂ]
      TensorProduct.lid ℂ (ExteriorAlgebra ℂ ({α : ι // Odd (w α)} →₀ ℂ))
        ((MvPolynomial.lcoeff ℂ e).rTensor
          (ExteriorAlgebra ℂ ({α : ι // Odd (w α)} →₀ ℂ)) (x m)))
    (hfin : ∀ k e, (Function.support (term k e)).Finite)
    (hfink : ∀ e, {k : ℕ | ∑ᶠ m, term k e m ≠ 0}.Finite)
    (t₀ : V ⊗[ℂ] (MvPowerSeries {α : ι // Even (w α)} (Polynomial ℂ) ⊗[ℂ]
      ExteriorAlgebra ℂ ({α : ι // Odd (w α)} →₀ ℂ)))
    (ht₀ : ∀ k e, superPolySeriesCoeffMap ℂ V w k e t₀ = ∑ᶠ m, term k e m)
    (hzero : ∀ e, superPolySeriesCoeffMap ℂ V w 0 e t₀ = superPolySeriesCoeffMap ℂ V w 0 e
      ((∑ᶠ α : {α : ι // Even (w α)}, κ α.val ⊗ₜ[ℂ]
        ((MvPowerSeries.X α : MvPowerSeries {α : ι // Even (w α)} (Polynomial ℂ)) ⊗ₜ[ℂ]
          (1 : ExteriorAlgebra ℂ ({α : ι // Odd (w α)} →₀ ℂ)))) +
      (∑ᶠ β : {α : ι // Odd (w α)}, κ β.val ⊗ₜ[ℂ]
        ((1 : MvPowerSeries {α : ι // Even (w α)} (Polynomial ℂ)) ⊗ₜ[ℂ]
          (ExteriorAlgebra.ι ℂ (Finsupp.single β 1))))))
    (hone : TensorProduct.rid ℂ V ((bΩ.coord ∅).lTensor V
      (superPolySeriesCoeffMap ℂ V w 1 0 t₀)) = z) :
    ∃! t : V ⊗[ℂ] TauCeti.SuperMvPowerSeries (fun α => (w α : ZMod 2))
        (AlgHom.id ℂ (Polynomial ℂ) : Polynomial ℂ →ₐ[ℂ] Polynomial ℂ),
      (∀ k ν, TensorProduct.rid ℂ V ((F k ν).lTensor V t) =
        ∑ᶠ m, ((MvPolynomial.basisMonomials {α : ι // Even (w α)} ℂ).tensorProduct bΩ).repr
          (x m) ν • p k m) ∧
      (∀ ν, TensorProduct.rid ℂ V ((F 0 ν).lTensor V t) =
        ∑ᶠ a : ι, ((MvPolynomial.basisMonomials {α : ι // Even (w α)} ℂ).tensorProduct bΩ).repr
          (bulkGenerator ℂ w a) ν • κ a) ∧
      TensorProduct.rid ℂ V ((F 1 (0, ∅)).lTensor V t) = z := by
  let O (j : Finset {α : ι // Odd (w α)}) :
      ExteriorAlgebra ℂ ({α : ι // Odd (w α)} →₀ ℂ) →ₗ[ℂ] ℂ := bΩ.coord j
  let Q (j : Finset {α : ι // Odd (w α)}) :
      V ⊗[ℂ] ExteriorAlgebra ℂ ({α : ι // Odd (w α)} →₀ ℂ) →ₗ[ℂ] V :=
    (TensorProduct.rid ℂ V).toLinearMap.comp ((O j).lTensor V)
  have hQ (j : Finset {α : ι // Odd (w α)}) (v : V)
      (ω : ExteriorAlgebra ℂ ({α : ι // Odd (w α)} →₀ ℂ)) :
      Q j (v ⊗ₜ[ℂ] ω) = bΩ.repr ω j • v := by
    simp only [Q, O, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
      TensorProduct.rid_tmul, Module.Basis.coord_apply]
  let u (k : ℕ) (ν : ({α : ι // Even (w α)} →₀ ℕ) × Finset {α : ι // Odd (w α)}) : V :=
    ∑ᶠ m, ((MvPolynomial.basisMonomials {α : ι // Even (w α)} ℂ).tensorProduct bΩ).repr
      (x m) ν • p k m
  have hu (k : ℕ) (ν : ({α : ι // Even (w α)} →₀ ℕ) × Finset {α : ι // Odd (w α)}) :
      Q ν.2 (∑ᶠ m, term k ν.1 m) = u k ν := by
    refine (map_finsum (Q ν.2) (hfin k ν.1)).trans (finsum_congr fun m => ?_)
    rw [hterm, hQ]
    exact congrArg (· • p k m) (bulkBasis_repr_apply w bΩ (x m) ν.1 ν.2).symm
  have hufin (ν : ({α : ι // Even (w α)} →₀ ℕ) × Finset {α : ι // Odd (w α)}) :
      {k | u k ν ≠ 0}.Finite := by
    refine (hfink ν.1).subset fun k hk h0 => hk ?_
    rw [← hu, h0, map_zero]
  obtain ⟨hinj, hsq, hsurj⟩ := evenOddExponent_bijective w expo hexpo
  obtain ⟨t, ht, huniq⟩ := superMvPowerSeries_tensor_existsUnique expo hinj hsq hsurj
    (Module.finBasis ℂ V) F hF u hufin
  refine ⟨t, ⟨ht, fun ν => ?_, ?_⟩, fun t' h' => huniq t' h'.1⟩
  · rw [ht, ← hu, ← ht₀, hzero]
    exact superPolySeriesCoeffMap_linear_repr w bΩ O (fun j ω => rfl) κ ν.1 ν.2
  · rw [ht, ← hu, ← ht₀]
    exact hone

end HodgeAtoms
