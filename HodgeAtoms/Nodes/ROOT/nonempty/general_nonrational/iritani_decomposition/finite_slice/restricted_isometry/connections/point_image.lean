module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_cone_bulk_completion
public import HodgeAtoms.Nodes.«def».iritani.cone_bulk_truncation_zero
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.substitution_coefficient.laurent_values
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.concrete_coefficients.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.novikov_parameter
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.signed_exponent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.substituted_series
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.koszul_word

/-!
The image of the coordinates of a cohomology point under a continuous substitution, read from the
substituted series of the point in another basis.
-/

public section

open scoped BigOperators TensorProduct DirectSum
open TauCeti

set_option quotPrecheck false
set_option autoImplicit false

namespace HodgeAtoms

open BlowupCoefficientRings

local notation "Pos" => {n : ℕ // 0 < n}
local notation "Idx[" d "]" =>
  (({a : Pos // Even (d a)} →₀ ℕ) × Finset {a : Pos // Odd (d a)})
local notation "𝒮(" p "," e "," A ")" =>
  NovikovSeries (SuperMvPowerSeries p (AlgHom.id A A)) _ e
local notation "Mon[" d "," τ "," n "]" =>
  ((Finsupp.subtypeDomain (fun j => Even (d j)) (Finsupp.mapDomain τ n),
    Finset.subtype (fun j => Odd (d j)) (Finsupp.mapDomain τ n).support) : Idx[d])
local notation "expo[" enum "," ν "]" =>
  ((Prod.fst ν).sum (fun n k => Finsupp.single (enum (Subtype.val n)) k) +
    ∑ n ∈ Prod.snd ν, Finsupp.single (enum (Subtype.val n)) 1)
local notation "sign[" w "," enum "," ν "]" =>
  bulkKoszulSign w (List.map (fun n => enum (Subtype.val n)) (Finset.sort (Prod.snd ν))).get

/-- Let `u` be the coordinates of a point `pt` in the basis `φ`. If the restriction of the coordinate
of `pt` in the basis `b` is the series `f i`, and `t i` is the element with the substituted series,
then a continuous substitution `σ` sends the coordinates `u` to the coordinates `v` of the point
`∑ i, b i ⊗ t i`. -/
theorem finiteSlice_point_image
    (degA : ℤ) (laur : LaurentGradedCompletionData ℂ 2 degA)
    (M : Type) [AddCommMonoid M] {Λ : Type} [AddCommGroup Λ] (val : M → Λ)
    (hval : Function.Injective val)
    (degM degMτ : M →+ ℤ) (wt wtτ : M →+ ℝ) (d dτ : Pos → ℕ)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 M inferInstance degM wt d)
    (dataτ : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 M inferInstance degMτ wtτ dτ)
    (e : M →+ ℝ) (hpos : ∀ β, β ≠ 0 → 0 < e β) (hfin : ∀ c : ℝ, {β | e β < c}.Finite)
    {K J : Type} [Fintype K] [LinearOrder K] [LinearOrder J] (p : K → ZMod 2)
    (cd : K → ℕ) (hpc : ∀ i, p i = (cd i : ZMod 2))
    (τ : K ↪ Pos) (hτ : StrictMono τ) (hcd : ∀ i, dτ (τ i) = cd i)
    (enum : Pos ≃ J) (w : J → ℤ) (hw : ∀ n, w (enum n) = 2 - (d n : ℤ))
    (coords : K → J →₀ ℂ) (hcoords : ∀ i a, coords i a ≠ 0 → (w a : ZMod 2) = p i)
    (hj : letI := laur.2.1
      letI := laur.2.2.1
      ∃ j : laur.1 →ₐ[ℂ] LaurentSeries (LaurentPolynomial ℂ),
      ∀ s k (z : ℤ), ((j s).coeff k).coeff z =
        if 0 ≤ z then laur.2.2.2.2.1.2.2 z.toNat k s else 0)
    (stride : ℤ) (hstride : 0 < stride)
    (V : K → 𝒮(p,e,LaurentSeries ℂ)) (h1 : ∀ i, ((V i).coeff 0).coeff 0 = 0)
    (hpar : ∀ i β n, ((V i).coeff β).coeff n ≠ 0 → (oddDegree p n : ZMod 2) = p i) :
    letI := laur.2.1
    letI := laur.2.2.1
    let hasSeries (f : 𝒮(p,e,LaurentSeries ℂ)) (y : coneBulkCompletedAlgebra dataτ) : Prop :=
      ∀ (β : M) (n : K →₀ ℕ) (z : ℕ) (k : ℤ), (∀ l, Odd (cd l) → n l ≤ 1) →
        laur.presentation.coefficient z k (coneBulkCoefficient dataτ β Mon[dτ,τ,n] y) =
          if z = 0 ∧ stride ∣ k then ((f.coeff β).coeff n).coeff (k / stride) else 0
    ∀ (v : K → coneBulkCompletedAlgebra dataτ)
      (σ : coneBulkCompletedAlgebra data →ₐ[ℂ] coneBulkCompletedAlgebra dataτ),
    (∀ i, v i ∈ finiteConeBulkCompletion dataτ (Finset.univ.map τ)) →
    (∀ i, hasSeries (V i) (v i)) →
    (∀ s, σ (laurentConeBulkScalar degA laur M degM wt d data s) =
      laurentConeBulkScalar degA laur M degMτ wtτ dτ dataτ s) →
    (∀ β, σ ((laurentConeBulkGenerators degA laur M degM wt d data).2.2.1 β) =
      (laurentConeBulkGenerators degA laur M degMτ wtτ dτ dataτ).2.2.1 β) →
    (∀ a, σ ((laurentConeBulkGenerators degA laur M degM wt d data).2.2.2 a) =
      ∑ i, coords i (enum a) • v i) →
    (∀ n, ∃ m, ∀ x, ConeBulkTruncationZero data m x → ConeBulkTruncationZero dataτ n (σ x)) →
    ∀ {B H H' L IH : Type} [Ring B] [Algebra ℂ B] (ε : B ≃ₐ[ℂ] coneBulkCompletedAlgebra dataτ)
      [AddCommGroup H] [Module ℂ H] [AddCommGroup H'] [Module ℂ H'] [Fintype L] [Fintype IH]
      (φ : Module.Basis L ℂ H) (b : Module.Basis IH ℂ H) (E : H ≃ₗ[ℂ] H')
      (pt : Λ × ℤ → (J →₀ ℕ) → H') (u : L → coneBulkCompletedAlgebra data)
      (f out : IH → 𝒮(p,e,LaurentSeries ℂ)) (t : IH → coneBulkCompletedAlgebra dataτ) (u' : L → B),
      (∀ i n l m, productCoeffLinear laur data AlgEquiv.refl val enum.symm n l m (u i) =
        if n = 0 then (φ.map E).repr (pt l m) i else 0) →
      (∀ β m k, ¬ stride ∣ k → pt (val β, k) m = 0) →
      (∀ i β n k, (((f i).coeff β).coeff n).coeff k = finiteSliceRestrictionCoefficient p coords
        (fun m => b.repr (E.symm (pt (val β, stride * k) m)) i) n) →
      (∀ i, NovikovSuperSubstitution p e V (f i) (out i)) →
      (∀ i, t i ∈ finiteConeBulkCompletion dataτ (Finset.univ.map τ) ∧ hasSeries (out i) (t i)) →
      ∑ l, φ l ⊗ₜ[ℂ] u' l = ∑ i, b i ⊗ₜ[ℂ] ε.symm (t i) →
      ∀ l, σ (u l) = ε (u' l) := by
  let := laur.2.1
  let := laur.2.2.1
  intro hasSeries v σ hv hvseries hσs hσQ hσb htr B H H' L IH _ _ ε _ _ _ _ _ _ φ b E pt u f out t u'
    hu hstr hf hsub ht hu'
  let s : IH → coneBulkCompletedAlgebra data := fun i => ∑ l, b.repr (φ l) i • u l
  have hs : ∀ i, σ (s i) = t i := by
    intro i
    refine finiteSlice_substitution_value degA laur M degM degMτ wt wtτ d dτ data dataτ e hpos hfin p
      cd hpc τ hτ hcd enum w (fun n => ?_) coords hcoords hj stride hstride V h1 hpar v σ hv hvseries
      hσs hσQ hσb htr (fun β m k => b.repr (E.symm (pt (val β, k) m)) i) (s i) (f i) (out i) (t i)
      (fun β m k hk => ?_) (fun β ν z k => ?_) (hf i) (hsub i) (ht i).1 (ht i).2
    · rw [hw]
      have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
      have hneg : ∀ x : ZMod 2, -x = x := by decide
      rw [Int.cast_sub, h2, zero_sub, hneg, Int.cast_natCast]
    · rw [hstr β m k hk, map_zero, map_zero, Finsupp.zero_apply]
    · have h := finiteSlice_signed_exponent laur data AlgEquiv.refl val hval enum w hw z β k ν (s i)
      have hC : productCoeffLinear laur data AlgEquiv.refl val enum.symm z (val β, k) expo[enum,ν]
          (s i) = if z = 0 then b.repr (E.symm (pt (val β, k) expo[enum,ν])) i else 0 := by
        dsimp only [s]
        rw [map_sum]
        by_cases hz : z = 0
        · rw [ite_eq_left hz]
          have h3 := congrArg (fun y => b.repr y i) (φ.sum_repr (E.symm (pt (val β, k) expo[enum,ν])))
          refine Eq.trans ?_ h3
          rw [map_sum, Finsupp.finsetSum_apply]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [map_smul, hu, ite_eq_left hz, map_smul, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
            mul_comm]
          rfl
        · rw [ite_eq_right hz]
          refine Finset.sum_eq_zero fun l _ => ?_
          rw [map_smul, hu, ite_eq_right hz, smul_zero]
      have hsq : (sign[w,enum,ν] : ℂ) * (sign[w,enum,ν] : ℂ) = 1 := by
        rw [← Int.cast_mul, QRR.bulkKoszulSign_mul_self, Int.cast_one]
      rw [hC] at h
      have h4 := congrArg (fun y => (sign[w,enum,ν] : ℂ) * y) h
      rw [← mul_assoc, hsq, one_mul] at h4
      refine h4.symm.trans ?_
      by_cases hz : z = 0
      · rw [ite_eq_left hz, ite_eq_left hz, zsmul_eq_mul]
      · rw [ite_eq_right hz, ite_eq_right hz, mul_zero]
  have hsum : ∑ l, φ l ⊗ₜ[ℂ] u l = ∑ i, b i ⊗ₜ[ℂ] s i := by
    dsimp only [s]
    simp only [TensorProduct.tmul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    conv_lhs => rw [← b.sum_repr (φ l)]
    rw [TensorProduct.sum_tmul]
    exact Finset.sum_congr rfl fun i _ => TensorProduct.smul_tmul _ _ _
  have h := finiteSlice_parameter_coordinates σ ε φ b u u' s t hsum hu' hs
  intro l
  have hl : ε.symm (σ (u l)) = u' l := congrFun h l
  rw [← hl, ε.apply_symm_apply]

end HodgeAtoms
