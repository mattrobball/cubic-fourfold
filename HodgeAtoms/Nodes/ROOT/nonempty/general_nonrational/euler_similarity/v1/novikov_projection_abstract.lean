module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.coefficient_landing.novikov_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.coefficient_landing.novikov_image_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.coefficient_landing.novikov_image_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.product_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.api
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.scalar_sequence.api
import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.convolution_equiv

public section

open scoped TensorProduct Classical BigOperators

namespace HodgeAtoms

open BlowupCoefficientRings

local notation "EvenIdxP[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdxP[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}

/-- Abstract construction of the `ℂ`-linear Novikov projection `p : A →ₗ[ℂ] S` realizing
`IsNovikovImage` on a presented cone-and-bulk completion, sending `1 ↦ 1`, absorbing `σ₀`,
killing left and right multiples of `z`, and satisfying the conditional product rule
`Good x ∨ Good y → p (x * y) = p x * p y`. -/
theorem novikovProjection_exists_abstract
    {S₀ : Type} [CommRing S₀] [Algebra ℂ S₀] {GS : ℤ → Submodule ℂ S₀}
    {Amb : Type} [AddCommMonoid Amb] {QW : AddSubmonoid Amb} [Finset.HasAntidiagonal QW]
    {degM : QW →+ ℤ} {wt : QW →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S₀ GS QW degM wt d)
    (lc : ℤ → S₀ →ₗ[ℂ] ℂ) (m₀ : ℕ)
    (f : S₀ →ₐ[ℂ] LaurentSeries ℂ)
    (hf : ∀ u k, (f u).coeff k = if (m₀ : ℤ) ∣ k then lc (k / (m₀ : ℤ)) u else 0)
    (hlc : ∀ (w : ℤ) (y : S₀), y ∈ GS w → ∃ k₀ : ℤ, ∀ k < k₀, lc k y = 0)
    {MY : Type} [AddCommMonoid MY] (ι : MY →+ Amb) (hι : Function.Injective ι)
    (energy : MY →+ ℝ)
    (hcompat : ∀ E : ℝ, ∃ C : ℝ, ∀ (β : MY) (c : QW), (c : Amb) = ι β → energy β < E →
      wt c ≤ C)
    (hMY_anti : ∀ β : MY, {p : MY × MY | p.1 + p.2 = β}.Finite)
    {σ : Type} [DecidableEq σ] (hb : σ → {a : ℕ // 0 < a}) (hhb : Function.Injective hb)
    (heven : ∀ i, Even (d (hb i)))
    {A : Type} [Ring A] [Algebra ℂ A]
    (toCompletion : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
    (σ₀ : A →ₐ[ℂ] A)
    (hσ₀ : ∀ (I : σ →₀ ℕ) (c : QW) (k : ℤ) (x : A),
      lc k (coneBulkCoefficient data c
          (I.mapDomain (fun i => (⟨hb i, heven i⟩ : EvenIdxP[d])), ∅) (toCompletion (σ₀ x))) =
        lc k (coneBulkCoefficient data c
          (I.mapDomain (fun i => (⟨hb i, heven i⟩ : EvenIdxP[d])), ∅) (toCompletion x)))
    (z : A)
    (hz_mul : ∀ (x : A) (c : QW) (mb : (EvenIdxP[d] →₀ ℕ) × Finset OddIdxP[d]) (k : ℤ),
      lc k (coneBulkCoefficient data c mb (toCompletion (x * z))) = 0)
    (hz_comm : ∀ x : A, z * x = x * z)
    (Good : A → Prop)
    (hGood_supp : ∀ x, Good x → ∀ (q : QW) (ν : (EvenIdxP[d] →₀ ℕ) × Finset OddIdxP[d]),
      coneBulkCoefficient data q ν (toCompletion x) ≠ 0 → ∃ β : MY, (q : Amb) = ι β)
    (hDiff_mem : ∀ (q₁ q₂ : QW) (β β₁ : MY),
      (q₁ : Amb) + (q₂ : Amb) = ι β → (q₁ : Amb) = ι β₁ → ∃ β₂ : MY, (q₂ : Amb) = ι β₂) :
    let B := TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy
    letI : CommRing B := TauCeti.NovikovSeries.instCommRing
    let S := MvPowerSeries σ B
    letI : CommRing S := MvPowerSeries.instCommRing
    ∃ p : A →ₗ[ℂ] S,
      (∀ x, IsNovikovImage data lc m₀ ι energy hb heven (toCompletion x) (p x)) ∧
      p 1 = 1 ∧
      (∀ x, p (σ₀ x) = p x) ∧
      (∀ x, p (x * z) = 0 ∧ p (z * x) = 0) ∧
      (∀ x y, Good x ∨ Good y → p (x * y) = p x * p y) := by
  intro B S
  let h_even : σ → EvenIdxP[d] := fun i => ⟨hb i, heven i⟩
  have hh_even : Function.Injective h_even := fun i j h => hhb (congrArg Subtype.val h)
  have hex : ∀ x : A, ∃ s : S,
      IsNovikovImage data lc m₀ ι energy hb heven (toCompletion x) s :=
    fun x => isNovikovImage_exists data lc m₀ hlc ι hι energy hcompat hb heven (toCompletion x)
  let pFun : A → S := fun x => (hex x).choose
  have hp_im : ∀ x : A, IsNovikovImage data lc m₀ ι energy hb heven (toCompletion x) (pFun x) :=
    fun x => (hex x).choose_spec
  have hp_coeff : ∀ (x : A) (I : σ →₀ ℕ) (β : MY),
      (MvPowerSeries.coeff I (pFun x)).coeff β =
        if h : ∃ c : QW, (c : Amb) = ι β then
          f (coneBulkCoefficient data h.choose (I.mapDomain h_even, ∅) (toCompletion x))
        else 0 := by
    intro x I β
    ext n
    rw [hp_im x I β n]
    by_cases hβ : ∃ c : QW, (c : Amb) = ι β
    · rw [dite_eq_left hβ, hf]
      by_cases hdvd : (m₀ : ℤ) ∣ n
      · rw [dite_eq_left ⟨hdvd, hβ⟩, ite_eq_left hdvd]
      · rw [dite_eq_right (fun h => hdvd h.1), ite_eq_right hdvd]
    · rw [dite_eq_right hβ, dite_eq_right (fun h => hβ h.2), HahnSeries.coeff_zero]
  have hp_add : ∀ x y : A, pFun (x + y) = pFun x + pFun y := by
    intro x y
    ext I : 1
    ext β : 1
    rw [map_add, TauCeti.NovikovSeries.coeff_add, hp_coeff (x + y) I β, hp_coeff x I β, hp_coeff y I β]
    split_ifs with hβ
    · rw [map_add, map_add, map_add]
    · rw [add_zero]
  let p : A →ₗ[ℂ] S :=
    { toFun := pFun
      map_add' := hp_add
      map_smul' := fun c x => by
        ext I : 1
        ext β : 1
        change (MvPowerSeries.coeff I (pFun (c • x))).coeff β =
          (c • MvPowerSeries.coeff I (pFun x)).coeff β
        rw [TauCeti.NovikovSeries.coeff_smul, hp_coeff (c • x) I β, hp_coeff x I β]
        split_ifs with hβ
        · rw [map_smul, map_smul]
          ext n
          rw [HahnSeries.coeff_smul, hf, hf, map_smul]
          split_ifs <;> simp
        · rw [smul_zero] }
  have hp_one : p 1 = 1 := by
    have hB : ((MvPolynomial.basisMonomials EvenIdxP[d] ℂ).tensorProduct
          (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdxP[d])).ExteriorAlgebra) (0, ∅) = 1 := by
      rw [Module.Basis.tensorProduct_apply, MvPolynomial.coe_basisMonomials]
      have hfun : (fun s : EvenIdxP[d] →₀ ℕ => MvPolynomial.monomial s (1 : ℂ)) 0 =
          MvPolynomial.monomial (0 : EvenIdxP[d] →₀ ℕ) (1 : ℂ) := rfl
      rw [hfun, MvPolynomial.monomial_zero', MvPolynomial.C_1]
      have hext : (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdxP[d])).ExteriorAlgebra ∅ = 1 := by
        rw [ExteriorAlgebra.basis_apply]
        exact ExteriorAlgebra.ιMulti_zero_apply _
      rw [hext]
      exact (Algebra.TensorProduct.one_def (R := ℂ) (A := MvPolynomial EvenIdxP[d] ℂ)
        (B := ExteriorAlgebra ℂ (OddIdxP[d] →₀ ℂ))).symm
    have hcoeff_one : ∀ (c : QW) (mb : (EvenIdxP[d] →₀ ℕ) × Finset OddIdxP[d]),
        coneBulkCoefficient data c mb (1 : coneBulkCompletedAlgebra data) =
          if c = 0 ∧ mb = (0, ∅) then 1 else 0 := by
      intro c mb
      rw [coneBulkCoefficient_eq_levelLift]
      have hg := (QuotientComponentProductData.scalarSequence_apply data.quotData 1
        (coneBulkCoefficientLevel wt c mb)).trans (data.quotData.scalar_mk _ 1)
      have h1 : (1 : degreewiseBulkCoordinateCompletion data.quotData) =
          degreewiseCompletionOf data.quotData 0 (data.quotData.scalarSequence 1) := rfl
      rw [h1, degreewiseCompletionLevelLift_of data.quotData _ _ _ 0 (data.quotData.scalarSequence 1)
        ⟨(1 : _), data.quotData.one_mem⟩ (by
          refine hg.trans ?_
          congr 1
          exact Subtype.ext (map_one _))]
      change coneTensorCoefficient (R := ℂ) (S := S₀) (M := QW) d c mb 1 = _
      rw [Algebra.TensorProduct.one_def, Algebra.TensorProduct.one_def,
        coneTensorCoefficient_tmul, ← hB, Module.Basis.repr_self, Finsupp.single_apply,
        AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single]
      by_cases hc0 : c = 0 <;> by_cases hmb0 : mb = (0, ∅)
      · subst hc0; subst hmb0; simp
      · subst hc0
        have hne : (0, (∅ : Finset OddIdxP[d])) ≠ mb := fun h => hmb0 h.symm
        simp [hmb0, hne]
      · simp [hc0]
      · simp [hc0]
    ext I : 1
    ext β : 1
    change (MvPowerSeries.coeff I (pFun 1)).coeff β = (MvPowerSeries.coeff I (1 : S)).coeff β
    rw [hp_coeff 1 I β, MvPowerSeries.coeff_one]
    by_cases hI : I = 0
    · subst hI
      rw [ite_eq_left rfl, TauCeti.NovikovSeries.coeff_one]
      by_cases hβ0 : β = 0
      · subst hβ0
        have hex0 : ∃ c : QW, (c : Amb) = ι 0 := ⟨0, by simp⟩
        rw [dite_eq_left hex0, ite_eq_left rfl, map_one]
        have hch0 : hex0.choose = 0 := Subtype.ext (hex0.choose_spec.trans (map_zero ι))
        rw [hch0, Finsupp.mapDomain_zero, hcoeff_one 0 (0, ∅), ite_eq_left ⟨rfl, rfl⟩, map_one]
      · rw [ite_eq_right hβ0]
        split_ifs with hexβ
        · rw [map_one, Finsupp.mapDomain_zero, hcoeff_one]
          have hne0 : hexβ.choose ≠ 0 := by
            intro hc0
            apply hβ0
            apply hι
            rw [map_zero, ← hexβ.choose_spec, hc0]
            rfl
          rw [ite_eq_right (fun h => hne0 h.1), map_zero]
        · rfl
    · rw [ite_eq_right hI, TauCeti.NovikovSeries.coeff_zero]
      split_ifs with hexβ
      · rw [map_one, hcoeff_one]
        have hIne : I.mapDomain h_even ≠ 0 := by
          intro hzero
          apply hI
          apply Finsupp.mapDomain_injective hh_even
          rw [hzero, Finsupp.mapDomain_zero]
        rw [ite_eq_right (fun h => hIne (congrArg Prod.fst h.2)), map_zero]
      · rfl
  have hp_sigma : ∀ x : A, p (σ₀ x) = p x := by
    intro x
    apply isNovikovImage_unique (hp_im (σ₀ x))
    intro I β n
    change ((MvPowerSeries.coeff I (pFun x)).coeff β).coeff n = _
    rw [hp_im x I β n]
    split_ifs with h
    · exact (hσ₀ I h.2.choose (n / (m₀ : ℤ)) x).symm
    · rfl
  have hp_z : ∀ x : A, p (x * z) = 0 ∧ p (z * x) = 0 := by
    intro x
    have hxz : p (x * z) = 0 := by
      ext I : 1
      ext β : 1
      ext n
      change ((MvPowerSeries.coeff I (pFun (x * z))).coeff β).coeff n =
        ((MvPowerSeries.coeff I (0 : S)).coeff β).coeff n
      rw [hp_im (x * z) I β n, map_zero, TauCeti.NovikovSeries.coeff_zero, HahnSeries.coeff_zero]
      split_ifs with h
      · exact hz_mul x h.2.choose (I.mapDomain h_even, ∅) (n / (m₀ : ℤ))
      · rfl
    exact ⟨hxz, by rw [hz_comm x]; exact hxz⟩
  have hp_mul : ∀ x y : A, Good x ∨ Good y → p (x * y) = p x * p y := by
    intro x y hgood
    ext I : 1
    ext β : 1
    change (MvPowerSeries.coeff I (pFun (x * y))).coeff β =
      (MvPowerSeries.coeff I (pFun x * pFun y)).coeff β
    rw [MvPowerSeries.coeff_mul, TauCeti.NovikovSeries.coeff_sum]
    let Sβ : Finset (MY × MY) := (hMY_anti β).toFinset
    let Sβ' : Finset (MY × MY) := Sβ.filter fun q =>
      (∃ c₁ : QW, (c₁ : Amb) = ι q.1) ∧ (∃ c₂ : QW, (c₂ : Amb) = ι q.2)
    have hRHS_expand :
        ∑ J ∈ Finset.HasAntidiagonal.antidiagonal I,
          (MvPowerSeries.coeff J.1 (pFun x) * MvPowerSeries.coeff J.2 (pFun y)).coeff β =
        ∑ J ∈ Finset.HasAntidiagonal.antidiagonal I, ∑ q ∈ Sβ',
          (MvPowerSeries.coeff J.1 (pFun x)).coeff q.1 *
            (MvPowerSeries.coeff J.2 (pFun y)).coeff q.2 := by
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [TauCeti.NovikovSeries.coeff_mul_eq_sum (s := Sβ)
        (fun q hq => (hMY_anti β).mem_toFinset.mp hq)
        (fun u v huv _ _ => (hMY_anti β).mem_toFinset.mpr huv)]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun q hqS hqnot => ?_
      have hnot : ¬ ((∃ c₁ : QW, (c₁ : Amb) = ι q.1) ∧ (∃ c₂ : QW, (c₂ : Amb) = ι q.2)) := by
        intro hboth
        exact hqnot (Finset.mem_filter.mpr ⟨hqS, hboth⟩)
      rw [hp_coeff x J.1 q.1, hp_coeff y J.2 q.2]
      by_cases h1 : ∃ c₁ : QW, (c₁ : Amb) = ι q.1
      · have h2 : ¬ ∃ c₂ : QW, (c₂ : Amb) = ι q.2 := fun h2 => hnot ⟨h1, h2⟩
        rw [dite_eq_right h2, mul_zero]
      · rw [dite_eq_right h1, zero_mul]
    rw [hRHS_expand, hp_coeff (x * y) I β]
    by_cases hβ : ∃ c : QW, (c : Amb) = ι β
    · rw [dite_eq_left hβ, map_mul]
      let c : QW := hβ.choose
      have hc_spec : (c : Amb) = ι β := hβ.choose_spec
      rw [coneBulkCoefficient_mul data (toCompletion x) (toCompletion y) c (I.mapDomain h_even, ∅)]
      have heven_bij : ∀ (G : (EvenIdxP[d] →₀ ℕ) → (EvenIdxP[d] →₀ ℕ) → S₀),
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (I.mapDomain h_even), G p.1 p.2 =
            ∑ J ∈ Finset.HasAntidiagonal.antidiagonal I,
              G (J.1.mapDomain h_even) (J.2.mapDomain h_even) := by
        intro G
        symm
        refine Finset.sum_bij (fun J _ => (J.1.mapDomain h_even, J.2.mapDomain h_even))
          ?_ ?_ ?_ (fun _ _ => rfl)
        · intro J hJ
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hJ ⊢
          rw [← Finsupp.mapDomain_add, hJ]
        · intro J₁ _ J₂ _ hEq
          have h1 := Finsupp.mapDomain_injective hh_even (congrArg Prod.fst hEq)
          have h2 := Finsupp.mapDomain_injective hh_even (congrArg Prod.snd hEq)
          exact Prod.ext h1 h2
        · rintro ⟨e₁, e₂⟩ he
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at he
          have hfin1 : (Function.support fun i => e₁ (h_even i)).Finite := by
            refine I.support.finite_toSet.subset fun i hi => ?_
            simp only [Function.mem_support, ne_eq] at hi
            simp only [Finset.mem_coe, Finsupp.mem_support_iff, ne_eq]
            intro hIi
            have hsum : e₁ (h_even i) + e₂ (h_even i) = 0 := by
              have hval := congrArg (fun g : EvenIdxP[d] →₀ ℕ => g (h_even i)) he
              simp only [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective hh_even, hIi] at hval
              exact hval
            exact hi (Nat.eq_zero_of_add_eq_zero hsum).1
          have hfin2 : (Function.support fun i => e₂ (h_even i)).Finite := by
            refine I.support.finite_toSet.subset fun i hi => ?_
            simp only [Function.mem_support, ne_eq] at hi
            simp only [Finset.mem_coe, Finsupp.mem_support_iff, ne_eq]
            intro hIi
            have hsum : e₁ (h_even i) + e₂ (h_even i) = 0 := by
              have hval := congrArg (fun g : EvenIdxP[d] →₀ ℕ => g (h_even i)) he
              simp only [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective hh_even, hIi] at hval
              exact hval
            exact hi (Nat.eq_zero_of_add_eq_zero hsum).2
          let I₁ : σ →₀ ℕ := Finsupp.ofSupportFinite (fun i => e₁ (h_even i)) hfin1
          let I₂ : σ →₀ ℕ := Finsupp.ofSupportFinite (fun i => e₂ (h_even i)) hfin2
          have hI₁ : I₁.mapDomain h_even = e₁ := by
            ext a
            by_cases ha : a ∈ Set.range h_even
            · obtain ⟨i, rfl⟩ := ha
              rw [Finsupp.mapDomain_apply_of_injective hh_even]
              exact congrFun Finsupp.ofSupportFinite_coe i
            · rw [Finsupp.mapDomain_of_notMem_range _ _ ha]
              have hval := congrArg (fun g : EvenIdxP[d] →₀ ℕ => g a) he
              rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ ha] at hval
              exact (Nat.eq_zero_of_add_eq_zero hval).1.symm
          have hI₂ : I₂.mapDomain h_even = e₂ := by
            ext a
            by_cases ha : a ∈ Set.range h_even
            · obtain ⟨i, rfl⟩ := ha
              rw [Finsupp.mapDomain_apply_of_injective hh_even]
              exact congrFun Finsupp.ofSupportFinite_coe i
            · rw [Finsupp.mapDomain_of_notMem_range _ _ ha]
              have hval := congrArg (fun g : EvenIdxP[d] →₀ ℕ => g a) he
              rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ ha] at hval
              exact (Nat.eq_zero_of_add_eq_zero hval).2.symm
          have hI12 : I₁ + I₂ = I := by
            apply Finsupp.mapDomain_injective hh_even
            rw [Finsupp.mapDomain_add, hI₁, hI₂, he]
          exact ⟨(I₁, I₂), Finset.HasAntidiagonal.mem_antidiagonal.mpr hI12, Prod.ext hI₁ hI₂⟩
      have hinner : ∀ e ∈ Finset.HasAntidiagonal.antidiagonal c,
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (I.mapDomain h_even),
            ∑ s ∈ (∅ : Finset OddIdxP[d]).powerset,
              oddMonomialSign d s (∅ \ s) •
                (coneBulkCoefficient data e.1 (p.1, s) (toCompletion x) *
                  coneBulkCoefficient data e.2 (p.2, ∅ \ s) (toCompletion y)) =
          ∑ J ∈ Finset.HasAntidiagonal.antidiagonal I,
            coneBulkCoefficient data e.1 (J.1.mapDomain h_even, ∅) (toCompletion x) *
              coneBulkCoefficient data e.2 (J.2.mapDomain h_even, ∅) (toCompletion y) := by
        intro e _
        rw [heven_bij (fun p₁ p₂ => ∑ s ∈ (∅ : Finset OddIdxP[d]).powerset,
          oddMonomialSign d s (∅ \ s) •
            (coneBulkCoefficient data e.1 (p₁, s) (toCompletion x) *
              coneBulkCoefficient data e.2 (p₂, ∅ \ s) (toCompletion y)))]
        refine Finset.sum_congr rfl fun J _ => ?_
        simp [oddMonomialSign_empty_right]
      rw [Finset.sum_congr rfl hinner]
      let C' : Finset (QW × QW) := (Finset.HasAntidiagonal.antidiagonal c).filter fun e =>
        (∃ β₁ : MY, (e.1 : Amb) = ι β₁) ∧ (∃ β₂ : MY, (e.2 : Amb) = ι β₂)
      have hfilter_C :
          ∑ e ∈ Finset.HasAntidiagonal.antidiagonal c,
            ∑ J ∈ Finset.HasAntidiagonal.antidiagonal I,
              coneBulkCoefficient data e.1 (J.1.mapDomain h_even, ∅) (toCompletion x) *
                coneBulkCoefficient data e.2 (J.2.mapDomain h_even, ∅) (toCompletion y) =
          ∑ e ∈ C',
            ∑ J ∈ Finset.HasAntidiagonal.antidiagonal I,
              coneBulkCoefficient data e.1 (J.1.mapDomain h_even, ∅) (toCompletion x) *
                coneBulkCoefficient data e.2 (J.2.mapDomain h_even, ∅) (toCompletion y) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun e he henot => ?_
        have hnot : ¬ ((∃ β₁ : MY, (e.1 : Amb) = ι β₁) ∧ (∃ β₂ : MY, (e.2 : Amb) = ι β₂)) :=
          fun h => henot (Finset.mem_filter.mpr ⟨he, h⟩)
        have hesum : (e.1 : Amb) + (e.2 : Amb) = ι β := by
          have h12 : e.1 + e.2 = c := Finset.HasAntidiagonal.mem_antidiagonal.mp he
          calc
            (e.1 : Amb) + (e.2 : Amb) = ((e.1 + e.2 : QW) : Amb) := rfl
            _ = (c : Amb) := congrArg Subtype.val h12
            _ = ι β := hc_spec
        refine Finset.sum_eq_zero fun J _ => ?_
        rcases hgood with hgx | hgy
        · by_cases hzx : coneBulkCoefficient data e.1 (J.1.mapDomain h_even, ∅) (toCompletion x) = 0
          · rw [hzx, zero_mul]
          · exfalso
            obtain ⟨β₁, hβ₁⟩ := hGood_supp x hgx e.1 (J.1.mapDomain h_even, ∅) hzx
            obtain ⟨β₂, hβ₂⟩ := hDiff_mem e.1 e.2 β β₁ hesum hβ₁
            exact hnot ⟨⟨β₁, hβ₁⟩, ⟨β₂, hβ₂⟩⟩
        · by_cases hzy : coneBulkCoefficient data e.2 (J.2.mapDomain h_even, ∅) (toCompletion y) = 0
          · rw [hzy, mul_zero]
          · exfalso
            obtain ⟨β₂, hβ₂⟩ := hGood_supp y hgy e.2 (J.2.mapDomain h_even, ∅) hzy
            obtain ⟨β₁, hβ₁⟩ := hDiff_mem e.2 e.1 β β₂ (by rw [add_comm]; exact hesum) hβ₂
            exact hnot ⟨⟨β₁, hβ₁⟩, ⟨β₂, hβ₂⟩⟩
      rw [hfilter_C, map_sum]
      simp_rw [map_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun J _ => ?_
      refine Finset.sum_bij
        (fun e (he : e ∈ C') => ((Finset.mem_filter.mp he).2.1.choose, (Finset.mem_filter.mp he).2.2.choose))
        ?_ ?_ ?_ ?_
      · intro e he
        obtain ⟨heA, h1, h2⟩ := Finset.mem_filter.mp he
        have hsum : h1.choose + h2.choose = β := by
          apply hι
          rw [map_add, ← h1.choose_spec, ← h2.choose_spec]
          have h12 : e.1 + e.2 = c := Finset.HasAntidiagonal.mem_antidiagonal.mp heA
          calc
            (e.1 : Amb) + (e.2 : Amb) = ((e.1 + e.2 : QW) : Amb) := rfl
            _ = (c : Amb) := congrArg Subtype.val h12
            _ = ι β := hc_spec
        exact Finset.mem_filter.mpr ⟨(hMY_anti β).mem_toFinset.mpr hsum,
          ⟨⟨e.1, h1.choose_spec⟩, ⟨e.2, h2.choose_spec⟩⟩⟩
      · intro e₁ he₁ e₂ he₂ hEq
        obtain ⟨-, h11, h12⟩ := Finset.mem_filter.mp he₁
        obtain ⟨-, h21, h22⟩ := Finset.mem_filter.mp he₂
        have hEq1 : h11.choose = h21.choose := congrArg Prod.fst hEq
        have hEq2 : h12.choose = h22.choose := congrArg Prod.snd hEq
        have hf1 : e₁.1 = e₂.1 := Subtype.ext (by
          rw [h11.choose_spec, h21.choose_spec, hEq1])
        have hf2 : e₁.2 = e₂.2 := Subtype.ext (by
          rw [h12.choose_spec, h22.choose_spec, hEq2])
        exact Prod.ext hf1 hf2
      · intro q hq
        obtain ⟨hqS, hc1, hc2⟩ := Finset.mem_filter.mp hq
        have hqsum : q.1 + q.2 = β := (hMY_anti β).mem_toFinset.mp hqS
        have hcsum : hc1.choose + hc2.choose = c := by
          apply Subtype.ext
          change (hc1.choose : Amb) + (hc2.choose : Amb) = (c : Amb)
          rw [hc1.choose_spec, hc2.choose_spec, ← map_add, hqsum, hc_spec]
        have hmemC' : (hc1.choose, hc2.choose) ∈ C' :=
          Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr hcsum,
            ⟨⟨q.1, hc1.choose_spec⟩, ⟨q.2, hc2.choose_spec⟩⟩⟩
        refine ⟨(hc1.choose, hc2.choose), hmemC', ?_⟩
        obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hmemC'
        exact Prod.ext (hι (h1.choose_spec.symm.trans hc1.choose_spec))
          (hι (h2.choose_spec.symm.trans hc2.choose_spec))
      · intro e he
        obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp he
        rw [map_mul, hp_coeff x J.1 h1.choose, hp_coeff y J.2 h2.choose]
        have hc1 : ∃ c₁ : QW, (c₁ : Amb) = ι h1.choose := ⟨e.1, h1.choose_spec⟩
        have hc2 : ∃ c₂ : QW, (c₂ : Amb) = ι h2.choose := ⟨e.2, h2.choose_spec⟩
        rw [dite_eq_left hc1, dite_eq_left hc2]
        have heq1 : hc1.choose = e.1 := Subtype.ext (hc1.choose_spec.trans h1.choose_spec.symm)
        have heq2 : hc2.choose = e.2 := Subtype.ext (hc2.choose_spec.trans h2.choose_spec.symm)
        rw [heq1, heq2]
    · rw [dite_eq_right hβ]
      symm
      refine Finset.sum_eq_zero fun J _ => Finset.sum_eq_zero fun q hq => ?_
      exfalso
      obtain ⟨hqS, ⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩ := Finset.mem_filter.mp hq
      have hqsum : q.1 + q.2 = β := (hMY_anti β).mem_toFinset.mp hqS
      apply hβ
      refine ⟨c₁ + c₂, ?_⟩
      change (c₁ : Amb) + (c₂ : Amb) = ι β
      rw [hc₁, hc₂, ← map_add, hqsum]
  exact ⟨p, hp_im, hp_one, hp_sigma, hp_z, hp_mul⟩

end HodgeAtoms
