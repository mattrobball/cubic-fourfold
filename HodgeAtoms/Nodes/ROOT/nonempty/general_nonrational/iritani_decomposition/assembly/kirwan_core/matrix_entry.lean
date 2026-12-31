module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.substitution_coefficient.assembly_core
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_scalar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_scalar.api

public import HodgeAtoms.Nodes.«def».iritani.finite_cone_bulk_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.signed_ratio
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.cone_parity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.parity_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.substitution_coefficient.slice_parity
import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution.unique_output

public noncomputable section

open scoped BigOperators TensorProduct DirectSum
open TauCeti

set_option quotPrecheck false

namespace HodgeAtoms

open BlowupCoefficientRings

local notation "Idx[" d "]" =>
  (({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) × Finset {a : {n : ℕ // 0 < n} // Odd (d a)})
local notation "𝒮(" p "," e "," A ")" =>
  NovikovSeries (SuperMvPowerSeries p (AlgHom.id A A)) _ e
local notation "Mon[" d "," τ "," n "]" =>
  ((Finsupp.subtypeDomain (fun j => Even (d j)) (Finsupp.mapDomain τ n),
    Finset.subtype (fun j => Odd (d j)) (Finsupp.mapDomain τ n).support) : Idx[d])

/-- Read the standard-basis matrix of the comparison on a finite slice by substituting
into the signed matrix ratio of the two input frames. -/
theorem kirwanMatrixEntry_coeff
    (degA : ℤ) (hdegA : degA < 0) (laur : LaurentGradedCompletionData ℂ 2 degA)
    (M : Type) [AddCommMonoid M] (degM degMτ : M →+ ℤ) (wt wtτ : M →+ ℝ)
    (d dτ : {a : ℕ // 0 < a} → ℕ)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 M inferInstance degM wt d)
    (dataτ : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 M inferInstance degMτ wtτ dτ)
    (e : M →+ ℝ) (hpos : ∀ β, β ≠ 0 → 0 < e β) (hfin : ∀ c : ℝ, {β | e β < c}.Finite)
    {K J : Type} [Fintype K] [LinearOrder K] [LinearOrder J] (p : K → ZMod 2)
    (τ : K ↪ {a : ℕ // 0 < a}) (hτ : StrictMono τ) (hp : ∀ i, p i = (dτ (τ i) : ZMod 2))
    (enum : {a : ℕ // 0 < a} ≃ J) (w : J → ℤ) (hw : ∀ n, (w (enum n) : ZMod 2) = (d n : ZMod 2))
    (coords : K → J →₀ ℂ) (hcoords : ∀ i a, coords i a ≠ 0 → (w a : ZMod 2) = p i)
    (hj : letI := laur.2.1
      letI := laur.2.2.1
      ∃ j : laur.1 →ₐ[ℂ] LaurentSeries (LaurentPolynomial ℂ),
      ∀ s k (z : ℤ), ((j s).coeff k).coeff z =
        if 0 ≤ z then laur.2.2.2.2.1.2.2 z.toNat k s else 0)
    (u : K → 𝒮(p,e,LaurentSeries ℂ)) (hu : ∀ i, ((u i).coeff 0).coeff 0 = 0)
    (hpar : ∀ i d m, ((u i).coeff d).coeff m ≠ 0 → (oddDegree p m : ZMod 2) = p i) :
    letI := laur.2.1
    letI := laur.2.2.1
    ∀ (v : K → coneBulkCompletedAlgebra dataτ)
    (σ : coneBulkCompletedAlgebra data →ₐ[ℂ] coneBulkCompletedAlgebra dataτ),
    (∀ i β n z k, OddSquarefree p n →
      laur.2.2.2.2.1.2.2 z k (coneBulkCoefficient dataτ β Mon[dτ,τ,n] (v i)) =
      if z = 0 then (((u i).coeff β).coeff n).coeff k else 0) →
    (∀ s, σ (laurentConeBulkScalar degA laur M degM wt d data s) =
      laurentConeBulkScalar degA laur M degMτ wtτ dτ dataτ s) →
    (∀ β, σ ((laurentConeBulkGenerators degA laur M degM wt d data).2.2.1 β) =
      (laurentConeBulkGenerators degA laur M degMτ wtτ dτ dataτ).2.2.1 β) →
    (∀ a, σ ((laurentConeBulkGenerators degA laur M degM wt d data).2.2.2 a) =
      ∑ i, coords i (enum a) • v i) →
    (∀ n, ∃ m, ∀ x, ConeBulkTruncationZero data m x → ConeBulkTruncationZero dataτ n (σ x)) →
    (∀ i, v i ∈ finiteConeBulkCompletion dataτ (Finset.univ.map τ)) →
    let R := coneBulkCompletedAlgebra data
    let B := Pi.basisFun R K
    let L := 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))
    let cf (x : R) β ν z k := laur.presentation.coefficient z k (coneBulkCoefficient data β ν x)
    let represents (x : R) (F : L) (i : K) : Prop :=
      ∃ (r : ℕ) (c : M → (J →₀ ℕ) → ℤ → ℕ → ℂ), (r : ZMod 2) = p i ∧
        (∀ β (ν : Idx[d]) z k, cf x β ν z k =
          bulkKoszulSign w (ν.2.sort.map fun n => enum n.val).get •
            c β (ν.1.sum (fun n k => Finsupp.single (enum n.val) k) +
              ∑ n ∈ ν.2, Finsupp.single (enum n.val) 1) k z) ∧
        ∀ β n k z, (((F.coeff β).coeff n).coeff k).coeff z =
          if 0 ≤ z then (-1 : ℂ) ^ (oddDegree p n * r) *
            finiteSliceRestrictionCoefficient p coords (fun m => c β m k z.toNat) n else 0
    ∀ (Ψ : (K → R) ≃ₗ[R] (K → R)) (a φ : K → K → R)
      (A Φ W : Matrix K K L), (∀ j, Ψ (a j) = φ j) →
      (∀ j i β ν z k, cf (a j i) β ν z k ≠ 0 ∨ cf (φ j i) β ν z k ≠ 0 ∨
        cf (Ψ (B j) i) β ν z k ≠ 0 → (ν.2.card : ZMod 2) = p j + p i) →
      (∀ i j, represents (a j i) (A i j) i) → (∀ i j, represents (φ j i) (Φ i j) i) →
      IsUnit A → (∀ i j, IsLoopBulkSubstitution p e u ((Φ * Ring.inverse A) i j) (W i j)) →
      ∀ i j β n (z : ℕ) k, (∀ l, Odd (dτ (τ l)) → n l ≤ 1) →
        laur.presentation.coefficient z k (coneBulkCoefficient dataτ β Mon[dτ,τ,n] (σ (Ψ (B j) i))) =
          (-1 : ℂ) ^ (oddDegree p n * (p i).val) *
            ((((W i j).coeff β).coeff n).coeff k).coeff (z : ℤ) := by
  let := laur.2.1
  let := laur.2.2.1
  obtain ⟨j, hj⟩ := hj
  intro v σ hv hσs hσQ hσb htr hvfin R B L cf represents Ψ a φ A Φ W hact hsupport hA hΦ hunit hW
  obtain ⟨ρ, hρ⟩ := coneBulkSliceSeries_exists dataτ e hpos hfin p τ hτ hp
    (j : laur.1 →+* LaurentSeries (LaurentPolynomial ℂ))
  obtain ⟨θ, hθ, -⟩ := loopBulkSubstitution_ringHom_values p e hpos hfin u hu hpar
  let E := fun i l => Ψ (B l) i
  have hsg : ∀ i l x F, represents x F i →
      (∀ β ν z k, cf x β ν z k ≠ 0 → (ν.2.card : ZMod 2) = p l + p i) →
      θ F = (-1) ^ ((p l + p i).val * (p i).val) * ρ (σ x) := by
    intro i l x F hr hx
    obtain ⟨r,c,hr,hc,hF⟩ := hr
    have he := kirwanSignedSubstitution data dataτ e hpos hfin p τ hτ hp enum w hw coords
      hcoords (fun z k s => laur.presentation.coefficient z k s) j hj u hu hpar v σ hv
      (fun s => ((congrArg σ (laurentConeBulkScalar_apply degA laur M degM wt d data s)).symm.trans
        (hσs s)).trans (laurentConeBulkScalar_apply degA laur M degMτ wtτ dτ dataτ s))
      (fun β => ((congrArg σ (laurentConeBulkGenerators_curve degA laur M degM wt d data β)).symm.trans
        (hσQ β)).trans (laurentConeBulkGenerators_curve degA laur M degMτ wtτ dτ dataτ β))
      (fun m => (congrArg σ (laurentConeBulkGenerators_bulk degA laur M degM wt d data m)).symm.trans
        (hσb m)) htr x F c hc (p l + p i) r hx hF θ hθ ρ hρ
    rw [hr] at he
    exact he
  obtain ⟨𝒜, hcomm, hmem⟩ := coneBulkParitySubgroups data
  have hbulk : ∀ m β ν z k, laur.presentation.coefficient z k (coneBulkCoefficient dataτ β ν
      (σ ((laurentConeBulkGenerators degA laur M degM wt d data).2.2.2 m))) ≠ 0 →
      z = 0 ∧ (ν.2.card : ZMod 2) = (d m : ZMod 2) := by
    intro m β ν z k hn
    rw [hσb, map_sum, map_sum] at hn
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    rw [map_smul, map_smul, smul_eq_mul] at hi
    have hc := left_ne_zero_of_mul hi
    have hy := right_ne_zero_of_mul hi
    have hf := (mem_finiteConeBulkCompletion dataτ _ _).mp (hvfin i) β ν
    have hnz : coneBulkCoefficient dataτ β ν (v i) ≠ 0 := fun hh => hy (by rw [hh, map_zero])
    obtain ⟨n, hnodd, rfl, hcard⟩ := kirwanSliceMon_preimage p τ hp ν
      (fun a ha => Classical.byContradiction fun h => hnz (hf (.inl ⟨a,ha,h⟩)))
      (fun a ha => Classical.byContradiction fun h => hnz (hf (.inr ⟨a,ha,h⟩)))
    have hval := hv i β n z k hnodd
    change laur.2.2.2.2.1.2.2 z k (coneBulkCoefficient dataτ β Mon[dτ,τ,n] (v i)) ≠ 0 at hy
    rw [hval] at hy
    split at hy
    · refine ⟨by assumption, ?_⟩
      rw [← hcard, ← hw, hcoords i (enum m) hc]
      exact hpar i β n fun h => hy (by rw [h, HahnSeries.coeff_zero])
    · exact (hy rfl).elim
  have hpres := kirwanSubstitution_parity hdegA laur data dataτ σ hσs hσQ htr hbulk
  have hE : ∀ i l β ν z k, cf (E i l) β ν z k ≠ 0 → (ν.2.card : ZMod 2) = p i + p l :=
    fun i l β ν z k hh => (hsupport l i β ν z k (.inr (.inr hh))).trans (add_comm _ _)
  let ψ := ρ.comp (σ : R →+* coneBulkCompletedAlgebra dataτ)
  have hraw : ∀ x b, (∀ β ν z k, cf x β ν z k ≠ 0 → (ν.2.card : ZMod 2) = b) → x ∈ 𝒜 b := by
    intro x b hx
    apply hmem
    intro β ν hn
    by_contra h
    exact hn (laur.presentation.eq_zero_of_coefficient _ fun z k =>
      Classical.byContradiction fun hh => h (hx β ν z k hh))
  intro i l β n z k hsq
  have hn := oddSquarefree_iff.mpr (show ∀ a, p a = 1 → n a ≤ 1 from fun a ha =>
    hsq a (ZMod.natCast_eq_one_iff_odd.mp ((hp a).symm.trans ha)))
  have he := kirwanSignedRatio_coeff 𝒜 hcomm p e a φ E
    (fun l i => hraw _ _ fun β ν z k hh => hsupport l i β ν z k (.inl hh))
    (fun i l => hraw _ _ (hE i l)) Ψ hact (fun _ _ => rfl) θ ψ A Φ hunit
    (fun i l => hsg i l _ _ (hA i l) fun β ν z k hh => hsupport l i β ν z k (.inl hh))
    (fun i l => hsg i l _ _ (hΦ i l) fun β ν z k hh => hsupport l i β ν z k (.inr (.inl hh)))
    (by
      intro i l β n k z hh
      apply coneBulkSliceSeries_parity dataτ e p τ hp (j : laur.1 →+* LaurentSeries
        (LaurentPolynomial ℂ)) ρ hρ (σ (E i l)) _ (hpres (E i l) _ (hE i l)) β n
      intro h
      apply hh
      change ((((ρ (σ (E i l))).coeff β).coeff n).coeff k).coeff z = 0
      rw [h]
      simp) i l β n k (z : ℤ)
  have hloop := IsLoopBulkSubstitution_unique_output p e u _ _ _ (hθ ((Φ * Ring.inverse A) i l)) (hW i l)
  change ((((ρ (σ (E i l))).coeff β).coeff n).coeff k).coeff (z : ℤ) = _ at he
  rw [hloop, hρ _ β n hn] at he
  refine Eq.trans ?_ he
  exact ((hj _ k z).trans (by rw [ite_eq_left (Int.natCast_nonneg z), Int.toNat_natCast])).symm

end HodgeAtoms
