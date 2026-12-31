module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.finite_series
public import HodgeAtoms.Nodes.«def».iritani.cone_bulk_truncation_zero
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution.api
public import Mathlib.RingTheory.LaurentSeries
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.level_lift_eq_zero_of_forall_limπ

public section

open scoped Classical TensorProduct
open TauCeti

namespace HodgeAtoms.BlowupCoefficientRings

/-- Evaluate a sum of substituted monomials by truncating at the level of
the requested coefficient, enlarging the finite set to cover Novikov support. -/
theorem finiteSlice_novikov_specialization {degA : ℤ}
    (laur : LaurentGradedCompletionData ℂ 2 degA)
    {M K : Type} [AddCommMonoid M] [Fintype K] [LinearOrder K]
    {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (ι : K ↪ {a : ℕ // 0 < a}) (c : K → ℕ) (hd : ∀ i, d (ι i) = c i)
    (parity : K → ZMod 2) (stride : ℤ) :
    letI : CommRing laur.carrier := laur.commRing
    letI : Algebra ℂ laur.carrier := laur.algebra
    let R := NovikovSeries (SuperMvPowerSeries parity
      (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) M wt
    ∀ (data : ConeBulkCompletionData ℂ laur.carrier laur.grading M degM wt d)
      (V : K → R) (f out : R) (x y : coneBulkCompletedAlgebra data)
      (terms : M × (K →₀ ℕ) → coneBulkCompletedAlgebra data),
      let scalar (β : M) (n : K →₀ ℕ) (z : ℕ) (k : ℤ) (a : coneBulkCompletedAlgebra data) :=
        let m := n.mapDomain ι
        let ν := (m.subtypeDomain (fun j => Even (d j)), m.support.subtype (fun j => Odd (d j)))
        laur.presentation.coefficient z k (coneBulkCoefficient data β ν a)
      let summand (β : M) (n : K →₀ ℕ) (t : M × (K →₀ ℕ)) :=
        (f.coeff t.1).coeff t.2 * ((NovikovSeries.single t.1 1 *
          (((t.2.support.sort).map fun i => V i ^ t.2 i).prod)).coeff β).coeff n
      NovikovSuperSubstitution parity wt V f out →
      x ∈ finiteConeBulkCompletion data (Finset.univ.map ι) →
      y ∈ finiteConeBulkCompletion data (Finset.univ.map ι) →
      (∀ l, ∃ S : Finset (M × (K →₀ ℕ)), ∀ T : Finset (M × (K →₀ ℕ)), S ⊆ T →
        ConeBulkTruncationZero data l (x - ∑ t ∈ T, terms t)) →
      (∀ β n z k, (∀ j, Odd (c j) → n j ≤ 1) → ∀ t,
        scalar β n z k (terms t) =
          if z = 0 ∧ stride ∣ k then (summand β n t).coeff (k / stride) else 0) →
      (∀ β n z k, (∀ j, Odd (c j) → n j ≤ 1) →
        scalar β n z k y =
          if z = 0 ∧ stride ∣ k then ((out.coeff β).coeff n).coeff (k / stride) else 0) →
      x = y := by
  let : CommRing laur.carrier := laur.commRing
  let : Algebra ℂ laur.carrier := laur.algebra
  intro R data V f out x y terms scalar summand hsub hx hy hlim hterm hout
  rw [NovikovSuperSubstitution_def] at hsub
  apply finiteSlice_series_ext laur ι c hd data x y hx hy
  intro β n z k hn
  let m := n.mapDomain ι
  let ν := (m.subtypeDomain (fun j => Even (d j)), m.support.subtype (fun j => Odd (d j)))
  obtain ⟨S, hS⟩ := hlim (coneBulkCoefficientLevel wt β ν)
  have hfin : (Function.support (summand β n)).Finite := (hsub β n).1
  let T := S ∪ hfin.toFinset
  have hT : Function.support (summand β n) ⊆ (T : Set (M × (K →₀ ℕ))) := by
    intro t ht
    exact Finset.mem_union_right _ (hfin.mem_toFinset.mpr ht)
  have heq : (out.coeff β).coeff n = ∑ t ∈ T, summand β n t :=
    (hsub β n).2.trans (finsum_eq_sum_of_support_subset _ hT)
  have hzero : coneBulkCoefficient data β ν (x - ∑ t ∈ T, terms t) = 0 := by
    rw [coneBulkCoefficient_eq_levelLift]
    exact degreewiseCompletionLevelLift_eq_zero_of_forall_limπ data.quotData
      (coneTensorCoefficient (R := ℂ) (S := laur.carrier) (M := M) d β ν)
      (coneTensorCoefficient_eq_zero_of_mem data β ν) _
      (coneBulkTruncationZero_component data _ _ (hS T Finset.subset_union_left))
  rw [map_sub, map_sum, sub_eq_zero] at hzero
  change laur.presentation.coefficient z k (coneBulkCoefficient data β ν x) = scalar β n z k y
  rw [hzero, map_sum, hout β n z k hn, heq, HahnSeries.coeff_sum]
  change ∑ t ∈ T, scalar β n z k (terms t) = _
  simp only [hterm β n z k hn]
  by_cases hz : z = 0 ∧ stride ∣ k
  · simp only [ite_eq_left hz]
  · simp only [ite_eq_right hz, Finset.sum_const_zero]

/-- The series are compared in the finite-slice basis while the evaluated
quantum product uses an independent rational basis after extension to ℂ. -/
theorem finiteSlice_parameter_coordinates
    {A B C H L I : Type} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    [Ring C] [Algebra ℂ C] [AddCommGroup H] [Module ℂ H] [Fintype L] [Fintype I]
    (σ : A →ₐ[ℂ] C) (ε : B ≃ₐ[ℂ] C) (φ : Module.Basis L ℂ H) (b : I → H)
    (u : L → A) (v : L → B) (s : I → A) (t : I → C)
    (hu : ∑ i, φ i ⊗ₜ[ℂ] u i = ∑ j, b j ⊗ₜ[ℂ] s j)
    (hv : ∑ i, φ i ⊗ₜ[ℂ] v i = ∑ j, b j ⊗ₜ[ℂ] ε.symm (t j))
    (ht : ∀ j, σ (s j) = t j) :
    (ε.symm.toAlgHom.comp σ) ∘ u = v := by
  let F := (ε.symm.toAlgHom.comp σ).toLinearMap
  have h := congrArg (F.lTensor H) hu
  simp only [map_sum, LinearMap.lTensor_tmul, F, AlgHom.toLinearMap_apply,
    AlgHom.comp_apply, AlgEquiv.coe_algHom, ht] at h
  rw [← hv] at h
  funext i
  have hi := congrArg (fun x => TensorProduct.lid ℂ B ((φ.coord i).rTensor B x)) h
  simpa [map_sum, LinearMap.rTensor_tmul, Module.Basis.coord_apply, Finsupp.single_apply,
    TensorProduct.lid_tmul, ite_smul] using hi

end HodgeAtoms.BlowupCoefficientRings
