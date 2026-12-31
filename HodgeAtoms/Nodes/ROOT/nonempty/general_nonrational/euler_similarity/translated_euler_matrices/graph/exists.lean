module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.product_formula
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.coefficient_landing.novikov_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map.api
public import HodgeAtoms.Nodes.def.iritani.graded_novikov_bulk.convolution_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.cone_bulk_coeff_vanishes_on_filtration
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.retained_bulk_coefficient.completion_discard

public section

open scoped TensorProduct Classical

namespace HodgeAtoms

open BlowupCoefficientRings

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])
local notation "Raw[" R ", " S ", " M ", " d "]" =>
  ((S ⊗[R] AddMonoidAlgebra R M) ⊗[R]
    (MvPolynomial EvenIdx[d] R ⊗[R] ExteriorAlgebra R (OddIdx[d] →₀ R)))

/-- The graph of the Novikov-image correspondence is a subalgebra of the product of
the completed algebra and the multivariate Novikov series ring. It carries the
support condition on curve classes outside the image of `ι`, is closed under
coordinatewise limits, and its coefficients vanish on every sufficiently deep
filtration ideal. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.exists"]
theorem novikovGraph_exists
    {S₀ : Type} [CommRing S₀] [Algebra ℂ S₀] {GS : ℤ → Submodule ℂ S₀}
    {Amb : Type} [AddCommMonoid Amb] {QW : AddSubmonoid Amb} [Finset.HasAntidiagonal QW]
    {degM : QW →+ ℤ} {wt : QW →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S₀ GS QW degM wt d)
    {A : Type} [Ring A] [Algebra ℂ A]
    (e : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
    (grading : ℤ × ZMod 2 → Submodule ℂ A) (𝒜 : ZMod 2 → Submodule ℂ A)
    (F : ℕ → Ideal A) (hstruct : IsActualConeBulkStructure data e grading 𝒜 F)
    (lc : ℤ → S₀ →ₗ[ℂ] ℂ) (m₀ : ℕ)
    (φ : S₀ →+* LaurentSeries ℂ)
    (hφ : ∀ y n, (φ y).coeff n = if (m₀ : ℤ) ∣ n then lc (n / m₀) y else 0)
    (hφc : ∀ c : ℂ, φ (algebraMap ℂ S₀ c) = algebraMap ℂ (LaurentSeries ℂ) c)
    {MY : Type} [AddCommMonoid MY] (ι : MY →+ Amb) (hι : Function.Injective ι)
    (energy : MY →+ ℝ)
    {σ : Type} (hb : σ → {a : ℕ // 0 < a}) (hbi : Function.Injective hb)
    (heven : ∀ H, Even (d (hb H))) :
    let mon (I : σ →₀ ℕ) := I.mapDomain (fun H => (⟨hb H, heven H⟩ :
            {a : {n : ℕ // 0 < n} // Even (d a)}))
    ∃ G : Subalgebra ℂ (A × MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY
energy)),
      (∀ x s, (x, s) ∈ G ↔
        (∀ (c : QW) (I : σ →₀ ℕ), (∀ β, (c : Amb) ≠ ι β) →
            φ (coneBulkCoefficient data c (mon I, ∅) (e x)) = 0) ∧
          IsNovikovImage data lc m₀ ι energy hb heven (e x) s) ∧
      (∀ (I : σ →₀ ℕ) (β : MY), ∃ m : ℕ, ∀ x s, (x, s) ∈ G → x ∈ F m →
          (MvPowerSeries.coeff I s).coeff β = 0) ∧
      (∀ x s, (∀ (m : ℕ) (I : σ →₀ ℕ) (β : MY), ∃ x' s', (x', s') ∈ G ∧ x - x' ∈ F m ∧
          (MvPowerSeries.coeff I s').coeff β = (MvPowerSeries.coeff I s).coeff β) →
        (x, s) ∈ G) := by
  classical
  let B : Type := TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy
  let S : Type := MvPowerSeries σ B
  letI hB_ring : CommRing B :=
    (inferInstance : CommRing (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy))
  letI hS_ring : CommRing S :=
    (inferInstance : CommRing (MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy)))
  letI hB_alg : Algebra ℂ B :=
    (inferInstance : Algebra ℂ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy))
  letI hS_alg : Algebra ℂ S :=
    (inferInstance : Algebra ℂ (MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy)))
  let f : σ → EvenIdx[d] := fun H => ⟨hb H, heven H⟩
  let mon : (σ →₀ ℕ) → (EvenIdx[d] →₀ ℕ) := fun I => I.mapDomain f
  let supp : A → Prop := fun x =>
    ∀ (c : QW) (I : σ →₀ ℕ), (∀ β, (c : Amb) ≠ ι β) →
      φ (coneBulkCoefficient data c (mon I, ∅) (e x)) = 0
  let carr : Set (A × S) :=
    {p | supp p.1 ∧ IsNovikovImage data lc m₀ ι energy hb heven (e p.1) p.2}

  -- Scalar compatibility of the coefficient homomorphism.
  have hφ_smul : ∀ (r : ℂ) (y : S₀),
      φ (r • y) = algebraMap ℂ (LaurentSeries ℂ) r * φ y := by
    intro r y
    calc
      φ (r • y) = φ (algebraMap ℂ S₀ r * y) := by rw [Algebra.smul_def]
      _ = φ (algebraMap ℂ S₀ r) * φ y := by rw [map_mul]
      _ = algebraMap ℂ (LaurentSeries ℂ) r * φ y := by rw [hφc r]

  -- Coefficientwise form of the Novikov-image predicate.
  have isNI_iff : ∀ (x : A) (s : S),
      IsNovikovImage data lc m₀ ι energy hb heven (e x) s ↔
        ∀ (I : σ →₀ ℕ) (β : MY),
          (MvPowerSeries.coeff I s).coeff β =
            if h : ∃ c : QW, (c : Amb) = ι β then
              φ (coneBulkCoefficient data h.choose (mon I, ∅) (e x))
            else 0 := by
    intro x s
    constructor
    · intro hNI I β
      by_cases hβ : ∃ c : QW, (c : Amb) = ι β
      · rw [dif_pos hβ]
        ext n
        rw [hφ, hNI I β n]
        by_cases hd : (m₀ : ℤ) ∣ n
        · have h' : (m₀ : ℤ) ∣ n ∧ ∃ c : QW, (c : Amb) = ι β := ⟨hd, hβ⟩
          rw [if_pos hd, dif_pos h']
        · have h' : ¬ ((m₀ : ℤ) ∣ n ∧ ∃ c : QW, (c : Amb) = ι β) := fun hh => hd hh.1
          rw [if_neg hd, dif_neg h']
      · rw [dif_neg hβ]
        ext n
        have h' : ¬ ((m₀ : ℤ) ∣ n ∧ ∃ c : QW, (c : Amb) = ι β) := fun hh => hβ hh.2
        have h0 : ((MvPowerSeries.coeff I s).coeff β).coeff n = 0 := by
          rw [hNI I β n, dif_neg h']
        rw [h0]
        simp
    · intro hcoeff I β n
      rw [hcoeff I β]
      by_cases hβ : ∃ c : QW, (c : Amb) = ι β
      · rw [dif_pos hβ]
        rw [hφ]
        by_cases hd : (m₀ : ℤ) ∣ n
        · have h' : (m₀ : ℤ) ∣ n ∧ ∃ c : QW, (c : Amb) = ι β := ⟨hd, hβ⟩
          rw [if_pos hd, dif_pos h']
        · have h' : ¬ ((m₀ : ℤ) ∣ n ∧ ∃ c : QW, (c : Amb) = ι β) := fun hh => hd hh.1
          rw [if_neg hd, dif_neg h']
      · rw [dif_neg hβ]
        have h' : ¬ ((m₀ : ℤ) ∣ n ∧ ∃ c : QW, (c : Amb) = ι β) := fun hh => hβ hh.2
        rw [dif_neg h']
        simp

  -- Injectivity and antidiagonal compatibility of `mon`.
  have hf_inj : Function.Injective f := by
    intro H₁ H₂ h
    apply hbi
    exact congrArg (fun x : EvenIdx[d] => (x : {n : ℕ // 0 < n})) h
  have hmon_inj : Function.Injective mon := by
    intro I J h
    exact Finsupp.mapDomain_injective hf_inj h
  have hmon_zero : ∀ I : σ →₀ ℕ, mon I = 0 ↔ I = 0 := by
    intro I
    constructor
    · intro h
      exact hmon_inj (h.trans Finsupp.mapDomain_zero.symm)
    · intro h
      rw [h]
      exact Finsupp.mapDomain_zero
  let fEmb : σ ↪ EvenIdx[d] := ⟨f, hf_inj⟩
  have hmon_anti : ∀ I : σ →₀ ℕ,
      Finset.image (Prod.map mon mon) (Finset.HasAntidiagonal.antidiagonal I) =
        Finset.HasAntidiagonal.antidiagonal (mon I) := by
    intro I
    have hmon_eq : mon = fun J : σ →₀ ℕ => Finsupp.embDomain fEmb J := by
      funext J
      exact (Finsupp.embDomain_eq_mapDomain fEmb J).symm
    rw [hmon_eq]
    exact Finsupp.image_prodMap_embDomain_antidiagonal fEmb I

  -- The cone-bulk coefficients of the unit at the retained bulk monomials.
  have hcoeff_one : ∀ (c : QW) (I : σ →₀ ℕ),
      coneBulkCoefficient data c (mon I, ∅)
        (1 : degreewiseBulkCoordinateCompletion data.quotData) =
        if c = 0 ∧ I = 0 then 1 else 0 := by
    intro c I
    let Bb : Module.Basis (BulkIndex[d]) ℂ
        (MvPolynomial EvenIdx[d] ℂ ⊗[ℂ] ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ)) :=
      (MvPolynomial.basisMonomials EvenIdx[d] ℂ).tensorProduct
        (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra
    have hB : Bb (0, ∅) = 1 := by
      change ((MvPolynomial.basisMonomials EvenIdx[d] ℂ).tensorProduct
        (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra) (0, ∅) = 1
      rw [Module.Basis.tensorProduct_apply, MvPolynomial.coe_basisMonomials]
      have hfun : (fun s : EvenIdx[d] →₀ ℕ => MvPolynomial.monomial s (1 : ℂ)) 0 =
          MvPolynomial.monomial (0 : EvenIdx[d] →₀ ℕ) (1 : ℂ) := rfl
      rw [hfun, MvPolynomial.monomial_zero', MvPolynomial.C_1]
      have hext : (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra ∅ = 1 := by
        rw [ExteriorAlgebra.basis_apply]
        exact ExteriorAlgebra.ιMulti_zero_apply _
      rw [hext]
      exact (Algebra.TensorProduct.one_def (R := ℂ) (A := MvPolynomial EvenIdx[d] ℂ)
        (B := ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ))).symm
    have hcan : (1 : degreewiseBulkCoordinateCompletion data.quotData) =
        degreewiseCompletionCanonicalMap data.quotData (1 : Raw[ℂ,S₀,QW,d]) := by
      exact (degreewiseCompletionCanonicalMap data.quotData).toRingHom.map_one'.symm
    conv_lhs =>
      rw [coneBulkCoefficient_eq_levelLift, hcan,
        degreewiseCompletionLevelLift_canonicalMap]
    conv_lhs =>
      rw [Algebra.TensorProduct.one_def, Algebra.TensorProduct.one_def,
        coneTensorCoefficient_tmul]
    change Bb.repr (1 : MvPolynomial EvenIdx[d] ℂ ⊗[ℂ]
        ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ)) (mon I, ∅) •
        ((1 : AddMonoidAlgebra ℂ QW).coeff c • (1 : S₀)) =
        if c = 0 ∧ I = 0 then 1 else 0
    have hrepr : Bb.repr (1 : MvPolynomial EvenIdx[d] ℂ ⊗[ℂ]
        ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ)) (mon I, ∅) =
        if (mon I, ∅) = (0, (∅ : Finset OddIdx[d])) then 1 else 0 := by
      rw [← hB, Module.Basis.repr_self, Finsupp.single_apply]
      by_cases h : (mon I, ∅) = (0, (∅ : Finset OddIdx[d]))
      · have h' : (0, (∅ : Finset OddIdx[d])) = (mon I, ∅) := h.symm
        rw [if_pos h', if_pos h]
      · have h' : ¬ ((0, (∅ : Finset OddIdx[d])) = (mon I, ∅)) := fun hh => h hh.symm
        rw [if_neg h', if_neg h]
    have hcoeff_alg : (1 : AddMonoidAlgebra ℂ QW).coeff c = if c = 0 then 1 else 0 := by
      rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single_apply]
      by_cases hc : c = 0
      · subst hc
        simp
      · have h0 : (0 : QW) ≠ c := fun h => hc h.symm
        simp [hc, h0]
    rw [hrepr, hcoeff_alg]
    by_cases hcase : c = 0 ∧ I = 0
    · have hc := hcase.1
      have hI := hcase.2
      rw [if_pos hcase]
      have hm : (mon I, ∅) = (0, (∅ : Finset OddIdx[d])) := by
        rw [hI]
        exact congrArg (fun z => (z, (∅ : Finset OddIdx[d])))
          (by rw [show mon 0 = Finsupp.mapDomain f 0 from rfl, Finsupp.mapDomain_zero])
      simp [hc, hm]
    · rw [if_neg hcase]
      by_cases hA : (mon I, ∅) = (0, (∅ : Finset OddIdx[d]))
      · have hc0 : c ≠ 0 := by
          intro hc
          exact hcase ⟨hc, (hmon_zero I).mp (congrArg Prod.fst hA)⟩
        simp [hA, hc0]
      · simp [hA]

  -- Constant series coefficients.
  have hconst_coeff : ∀ (r : ℂ) (I : σ →₀ ℕ) (β : MY),
      (MvPowerSeries.coeff (R := B) I (algebraMap ℂ S r : S)).coeff β =
        if I = 0 ∧ β = 0 then algebraMap ℂ (LaurentSeries ℂ) r else 0 := by
    intro r I β
    rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C]
    by_cases hI : I = 0
    · rw [if_pos hI]
      rw [TauCeti.NovikovSeries.algebraMap_apply]
      by_cases hβ : β = 0
      · rw [hβ, TauCeti.NovikovSeries.coeff_single_same]
        simp [hI]
      · rw [TauCeti.NovikovSeries.coeff_single_of_ne hβ]
        simp [hI, hβ]
    · rw [if_neg hI]
      simp [hI]

  -- Membership of complex constants.
  have const_mem : ∀ r : ℂ,
      (algebraMap ℂ A r, algebraMap ℂ S r) ∈ carr := by
    intro r
    constructor
    · intro c I hc
      have hc0 : c ≠ 0 := by
        intro h
        exact hc 0 (by rw [map_zero ι, h]; rfl)
      rw [e.commutes r, Algebra.algebraMap_eq_smul_one]
      rw [map_smul, hcoeff_one c I]
      have hcond : ¬ (c = 0 ∧ I = 0) := fun h => hc0 h.1
      rw [if_neg hcond, smul_zero, map_zero]
    · rw [isNI_iff]
      intro I β
      rw [hconst_coeff r I β]
      by_cases hβ : ∃ c : QW, (c : Amb) = ι β
      · rw [dif_pos hβ]
        have hφr : φ (r • (1 : S₀)) = algebraMap ℂ (LaurentSeries ℂ) r := by
          rw [hφ_smul r 1, map_one, mul_one]
        have harg : e (algebraMap ℂ A r) = r • (1 : coneBulkCompletedAlgebra data) := by
          rw [e.commutes r, Algebra.algebraMap_eq_smul_one]
        rw [harg, map_smul, hcoeff_one hβ.choose I]
        by_cases hcase : hβ.choose = 0 ∧ I = 0
        · rw [if_pos hcase]
          have hI0 := hcase.2
          have hc0 := hcase.1
          have hβ0 : β = 0 := by
            apply hι
            have h := hβ.choose_spec
            rw [hc0] at h
            have h' : ι β = (0 : Amb) := h.symm
            simpa using h'
          rw [if_pos ⟨hI0, hβ0⟩, hφr]
        · rw [if_neg hcase]
          have hnot : ¬ (I = 0 ∧ β = 0) := by
            rintro ⟨hI0, hβ0⟩
            apply hcase
            refine ⟨?_, hI0⟩
            apply Subtype.ext
            calc (hβ.choose : Amb) = ι β := hβ.choose_spec
              _ = ι 0 := by rw [hβ0]
              _ = ((0 : QW) : Amb) := by rw [map_zero ι]; rfl
          rw [if_neg hnot]
          simp
      · rw [dif_neg hβ]
        have hnot : ¬ (I = 0 ∧ β = 0) := by
          rintro ⟨hI0, hβ0⟩
          apply hβ
          refine ⟨0, ?_⟩
          rw [hβ0, map_zero ι]
          rfl
        rw [if_neg hnot]

  -- Closure of the support condition under products.
  have mul_supp : ∀ {x y : A}, supp x → supp y → supp (x * y) := by
    intro x y hx hy c I hc
    have hkey : coneBulkCoefficient data c (mon I, ∅) (e (x * y)) =
        ∑ e' ∈ Finset.HasAntidiagonal.antidiagonal c, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (mon I),
          coneBulkCoefficient data e'.1 (p.1, ∅) (e x) *
          coneBulkCoefficient data e'.2 (p.2, ∅) (e y) := by
      rw [map_mul e x y]
      rw [coneBulkCoefficient_mul data (e x) (e y) c (mon I, ∅)]
      simp only [Finset.powerset_empty, Finset.mem_singleton, Finset.sum_singleton,
        Finset.sdiff_self, oddMonomialSign_empty_right]
      simp
    have hsum : φ (coneBulkCoefficient data c (mon I, ∅) (e (x * y))) =
        ∑ e' ∈ Finset.HasAntidiagonal.antidiagonal c, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (mon I),
          φ (coneBulkCoefficient data e'.1 (p.1, ∅) (e x)) *
          φ (coneBulkCoefficient data e'.2 (p.2, ∅) (e y)) := by
      rw [hkey]
      simp only [map_sum, map_mul]
    rw [hsum]
    refine Finset.sum_eq_zero fun e' he' => Finset.sum_eq_zero fun p hp => ?_
    have hpimg : p ∈ Finset.image (Prod.map mon mon) (Finset.HasAntidiagonal.antidiagonal I) := by
      rw [hmon_anti I]
      exact hp
    obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp hpimg
    have hp1 : p.1 = mon q.1 := by
      rw [← hqp]
      rfl
    have hp2 : p.2 = mon q.2 := by
      rw [← hqp]
      rfl
    rw [hp1, hp2]
    have hgood : ¬ (∃ β₁ : MY, ι β₁ = (e'.1 : Amb)) ∨
        ¬ (∃ β₂ : MY, ι β₂ = (e'.2 : Amb)) := by
      by_contra h
      push_neg at h
      obtain ⟨β₁, hβ₁⟩ := h.1
      obtain ⟨β₂, hβ₂⟩ := h.2
      apply hc (β₁ + β₂)
      have hsum' : (e'.1 : Amb) + (e'.2 : Amb) = (c : Amb) := by
        have he := Finset.HasAntidiagonal.mem_antidiagonal.mp he'
        exact congrArg (fun z : QW => (z : Amb)) he
      calc
        (c : Amb) = (e'.1 : Amb) + (e'.2 : Amb) := hsum'.symm
        _ = ι β₁ + ι β₂ := by rw [← hβ₁, ← hβ₂]
        _ = ι (β₁ + β₂) := (map_add ι β₁ β₂).symm
    rcases hgood with h1 | h2
    · have := hx e'.1 q.1 (fun β h => h1 ⟨β, h.symm⟩)
      rw [this, zero_mul]
    · have := hy e'.2 q.2 (fun β h => h2 ⟨β, h.symm⟩)
      rw [this, mul_zero]

  -- Closure of the Novikov-image predicate under products.
  have mul_NI : ∀ {x y : A} {s t : S}, supp x → supp y →
      IsNovikovImage data lc m₀ ι energy hb heven (e x) s →
      IsNovikovImage data lc m₀ ι energy hb heven (e y) t →
      IsNovikovImage data lc m₀ ι energy hb heven (e (x * y)) (s * t) := by
    intro x y s t hxs hys hnx hny
    rw [isNI_iff] at hnx hny ⊢
    intro I β
    by_cases hβ : ∃ c : QW, (c : Amb) = ι β
    · rw [dif_pos hβ, map_mul e x y]
      let c0 : QW := hβ.choose
      have hc0 : (c0 : Amb) = ι β := hβ.choose_spec
      have hRHS : φ (coneBulkCoefficient data c0 (mon I, ∅) (e x * e y)) =
          ∑ e' ∈ Finset.HasAntidiagonal.antidiagonal c0, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal I,
            φ (coneBulkCoefficient data e'.1 (mon p.1, ∅) (e x)) *
            φ (coneBulkCoefficient data e'.2 (mon p.2, ∅) (e y)) := by
        calc
          φ (coneBulkCoefficient data c0 (mon I, ∅) (e x * e y))
              = ∑ e' ∈ Finset.HasAntidiagonal.antidiagonal c0, ∑ p' ∈ Finset.HasAntidiagonal.antidiagonal (mon I),
                  φ (coneBulkCoefficient data e'.1 (p'.1, ∅) (e x)) *
                  φ (coneBulkCoefficient data e'.2 (p'.2, ∅) (e y)) := by
                rw [coneBulkCoefficient_mul data (e x) (e y) c0 (mon I, ∅)]
                simp only [Finset.powerset_empty, Finset.mem_singleton, Finset.sum_singleton,
                  Finset.sdiff_self, oddMonomialSign_empty_right]
                simp only [map_sum, map_mul]
                simp
          _ = ∑ e' ∈ Finset.HasAntidiagonal.antidiagonal c0, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal I,
                  φ (coneBulkCoefficient data e'.1 (mon p.1, ∅) (e x)) *
                  φ (coneBulkCoefficient data e'.2 (mon p.2, ∅) (e y)) := by
                refine Finset.sum_congr rfl fun e' he' => ?_
                refine (Finset.sum_bij
                  (s := Finset.HasAntidiagonal.antidiagonal I)
                  (t := Finset.HasAntidiagonal.antidiagonal (mon I))
                  (f := fun p : (σ →₀ ℕ) × (σ →₀ ℕ) =>
                    φ (coneBulkCoefficient data e'.1 (mon p.1, ∅) (e x)) *
                    φ (coneBulkCoefficient data e'.2 (mon p.2, ∅) (e y)))
                  (g := fun p' : (EvenIdx[d] →₀ ℕ) × (EvenIdx[d] →₀ ℕ) =>
                    φ (coneBulkCoefficient data e'.1 (p'.1, ∅) (e x)) *
                    φ (coneBulkCoefficient data e'.2 (p'.2, ∅) (e y)))
                  (fun p hp => (mon p.1, mon p.2)) ?_ ?_ ?_ ?_).symm
                · intro p hp
                  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
                  rw [← Finsupp.mapDomain_add, hp]
                · intro p1 hp1 p2 hp2 hf
                  exact Prod.ext (hmon_inj (congrArg Prod.fst hf))
                    (hmon_inj (congrArg Prod.snd hf))
                · intro p' hp'
                  have hpimg : p' ∈ Finset.image (Prod.map mon mon)
                      (Finset.HasAntidiagonal.antidiagonal I) := by
                    rw [hmon_anti I]
                    exact hp'
                  obtain ⟨p, hp, hpf⟩ := Finset.mem_image.mp hpimg
                  exact ⟨p, hp, by simpa [Prod.map] using hpf⟩
                · intro p hp
                  rfl
      let goodP : QW × QW → Prop := fun e' =>
        (∃ β₁ : MY, ι β₁ = (e'.1 : Amb)) ∧ (∃ β₂ : MY, ι β₂ = (e'.2 : Amb))
      let qOf : QW × QW → MY × MY := fun e' =>
        if h : goodP e' then (h.1.choose, h.2.choose) else (0, 0)
      let goodE : Finset (QW × QW) := (Finset.HasAntidiagonal.antidiagonal c0).filter goodP
      let Gset : Finset (MY × MY) := goodE.image qOf
      let V : Finset (MY × MY) :=
        (Finset.HasAntidiagonal.antidiagonal I).biUnion
          (fun p => (TauCeti.NovikovSeries.finite_setOf_add_eq
            (MvPowerSeries.coeff p.1 s) (MvPowerSeries.coeff p.2 t) β).toFinset) ∪ Gset
      have hqOf : ∀ e' (hg : goodP e'), qOf e' = (hg.1.choose, hg.2.choose) := by
        intro e' hg
        simp [qOf, hg]
      have hV_sum : ∀ q ∈ V, q.1 + q.2 = β := by
        intro q hq
        rcases Finset.mem_union.mp hq with hq | hq
        · rw [Finset.mem_biUnion] at hq
          obtain ⟨p, hp, hqp⟩ := hq
          have hmem := (Set.Finite.mem_toFinset _).mp hqp
          exact hmem.1
        · obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hq
          obtain ⟨he'anti, hgood⟩ := Finset.mem_filter.mp he'
          have hsumQW : e'.1 + e'.2 = c0 :=
            Finset.HasAntidiagonal.mem_antidiagonal.mp he'anti
          have hqeq : qOf e' = (hgood.1.choose, hgood.2.choose) := hqOf e' hgood
          apply hι
          calc
            ι ((qOf e').1 + (qOf e').2) = ι (hgood.1.choose + hgood.2.choose) := by
              rw [hqeq]
            _ = ι hgood.1.choose + ι hgood.2.choose := map_add ι _ _
            _ = (e'.1 : Amb) + (e'.2 : Amb) := by
              rw [hgood.1.choose_spec, hgood.2.choose_spec]
            _ = ((e'.1 + e'.2 : QW) : Amb) := rfl
            _ = (c0 : Amb) := by rw [hsumQW]
            _ = ι β := hc0
      have hV_mem_support : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal I, ∀ u v : MY,
          u + v = β →
          (MvPowerSeries.coeff p.1 s).coeff u ≠ 0 →
          (MvPowerSeries.coeff p.2 t).coeff v ≠ 0 → (u, v) ∈ V := by
        intro p hp u v huv hu hv
        have hmem : (u, v) ∈ (TauCeti.NovikovSeries.finite_setOf_add_eq
            (MvPowerSeries.coeff p.1 s) (MvPowerSeries.coeff p.2 t) β).toFinset := by
          rw [Set.Finite.mem_toFinset]
          exact ⟨huv, hu, hv⟩
        exact Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨p, hp, hmem⟩)
      have hnot_mem_Gset : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal I, ∀ q ∈ V, q ∉ Gset →
          (MvPowerSeries.coeff p.1 s).coeff q.1 *
            (MvPowerSeries.coeff p.2 t).coeff q.2 = 0 := by
        intro p hp q hq hqnot
        by_contra hprod
        have hne1 : (MvPowerSeries.coeff p.1 s).coeff q.1 ≠ 0 := by
          intro h; exact hprod (by rw [h, zero_mul])
        have hne2 : (MvPowerSeries.coeff p.2 t).coeff q.2 ≠ 0 := by
          intro h; exact hprod (by rw [h, mul_zero])
        have h1 : ∃ c : QW, (c : Amb) = ι q.1 := by
          by_contra h1
          have h := hnx p.1 q.1
          rw [dif_neg h1] at h
          exact hne1 h
        have h2 : ∃ c : QW, (c : Amb) = ι q.2 := by
          by_contra h2
          have h := hny p.2 q.2
          rw [dif_neg h2] at h
          exact hne2 h
        have hqsum : q.1 + q.2 = β := hV_sum q hq
        let e' : QW × QW := (h1.choose, h2.choose)
        have hgood : goodP e' := by
          refine ⟨⟨q.1, ?_⟩, ⟨q.2, ?_⟩⟩
          · exact h1.choose_spec.symm
          · exact h2.choose_spec.symm
        have he'anti : e' ∈ Finset.HasAntidiagonal.antidiagonal c0 := by
          rw [Finset.HasAntidiagonal.mem_antidiagonal]
          apply Subtype.ext
          calc
            ((e'.1 + e'.2 : QW) : Amb) = (e'.1 : Amb) + (e'.2 : Amb) := rfl
            _ = (h1.choose : Amb) + (h2.choose : Amb) := rfl
            _ = ι q.1 + ι q.2 := by rw [h1.choose_spec, h2.choose_spec]
            _ = ι (q.1 + q.2) := (map_add ι q.1 q.2).symm
            _ = ι β := by rw [hqsum]
            _ = (c0 : Amb) := hc0.symm
        have he'goodE : e' ∈ goodE := Finset.mem_filter.mpr ⟨he'anti, hgood⟩
        have hqeq : qOf e' = q := by
          rw [hqOf e' hgood]
          apply Prod.ext
          · apply hι
            exact hgood.1.choose_spec.trans h1.choose_spec
          · apply hι
            exact hgood.2.choose_spec.trans h2.choose_spec
        have : q ∈ Gset := Finset.mem_image.mpr ⟨e', he'goodE, hqeq⟩
        exact hqnot this
      have hgoodterm : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal I, ∀ e' ∈ Finset.HasAntidiagonal.antidiagonal c0,
          φ (coneBulkCoefficient data e'.1 (mon p.1, ∅) (e x)) *
            φ (coneBulkCoefficient data e'.2 (mon p.2, ∅) (e y)) =
          if goodP e' then
            (MvPowerSeries.coeff p.1 s).coeff (qOf e').1 *
              (MvPowerSeries.coeff p.2 t).coeff (qOf e').2
          else 0 := by
        intro p hp e' he'
        by_cases hg : goodP e'
        · rw [if_pos hg]
          have hf1 : φ (coneBulkCoefficient data e'.1 (mon p.1, ∅) (e x)) =
              (MvPowerSeries.coeff p.1 s).coeff (qOf e').1 := by
            have h1 : ∃ c : QW, (c : Amb) = ι (qOf e').1 := by
              refine ⟨e'.1, ?_⟩
              rw [hqOf e' hg]
              exact (hg.1.choose_spec).symm
            rw [hnx p.1 (qOf e').1, dif_pos h1]
            have hch : h1.choose = e'.1 := by
              apply Subtype.ext
              rw [h1.choose_spec, hqOf e' hg]
              exact hg.1.choose_spec
            rw [hch]
          have hf2 : φ (coneBulkCoefficient data e'.2 (mon p.2, ∅) (e y)) =
              (MvPowerSeries.coeff p.2 t).coeff (qOf e').2 := by
            have h2 : ∃ c : QW, (c : Amb) = ι (qOf e').2 := by
              refine ⟨e'.2, ?_⟩
              rw [hqOf e' hg]
              exact (hg.2.choose_spec).symm
            rw [hny p.2 (qOf e').2, dif_pos h2]
            have hch : h2.choose = e'.2 := by
              apply Subtype.ext
              rw [h2.choose_spec, hqOf e' hg]
              exact hg.2.choose_spec
            rw [hch]
          rw [hf1, hf2]
        · rw [if_neg hg]
          by_cases h1 : ∃ β₁ : MY, ι β₁ = (e'.1 : Amb)
          · have h2 : ¬ ∃ β₂ : MY, ι β₂ = (e'.2 : Amb) := fun h2 => hg ⟨h1, h2⟩
            have hzero : φ (coneBulkCoefficient data e'.2 (mon p.2, ∅) (e y)) = 0 :=
              hys e'.2 p.2 (fun β h => h2 ⟨β, h.symm⟩)
            rw [hzero, mul_zero]
          · have hzero : φ (coneBulkCoefficient data e'.1 (mon p.1, ∅) (e x)) = 0 :=
              hxs e'.1 p.1 (fun β h => h1 ⟨β, h.symm⟩)
            rw [hzero, zero_mul]
      have hsumGoodE : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal I,
          ∑ q ∈ V, (MvPowerSeries.coeff p.1 s).coeff q.1 *
            (MvPowerSeries.coeff p.2 t).coeff q.2 =
          ∑ e' ∈ Finset.HasAntidiagonal.antidiagonal c0,
            φ (coneBulkCoefficient data e'.1 (mon p.1, ∅) (e x)) *
            φ (coneBulkCoefficient data e'.2 (mon p.2, ∅) (e y)) := by
        intro p hp
        calc
          ∑ q ∈ V, (MvPowerSeries.coeff p.1 s).coeff q.1 *
              (MvPowerSeries.coeff p.2 t).coeff q.2
              = ∑ q ∈ Gset, (MvPowerSeries.coeff p.1 s).coeff q.1 *
                  (MvPowerSeries.coeff p.2 t).coeff q.2 := by
                refine (Finset.sum_subset (s₁ := Gset) (s₂ := V)
                  (fun q hq => ?_) (fun q hq hqnot => ?_)).symm
                · have : q ∈ Gset := hq
                  exact Finset.mem_union_right _ this
                · exact hnot_mem_Gset p hp q hq hqnot
          _ = ∑ e' ∈ goodE,
                (MvPowerSeries.coeff p.1 s).coeff (qOf e').1 *
                (MvPowerSeries.coeff p.2 t).coeff (qOf e').2 := by
                rw [show Gset = goodE.image qOf from rfl]
                refine Finset.sum_image ?_
                intro e1 he1 e2 he2 hq
                have hg1 : goodP e1 := (Finset.mem_filter.mp he1).2
                have hg2 : goodP e2 := (Finset.mem_filter.mp he2).2
                rw [hqOf e1 hg1, hqOf e2 hg2] at hq
                have hfst : hg1.1.choose = hg2.1.choose := by
                  simpa using congrArg Prod.fst hq
                have hsnd : hg1.2.choose = hg2.2.choose := by
                  simpa using congrArg Prod.snd hq
                apply Prod.ext
                · apply Subtype.ext
                  calc (e1.1 : Amb) = ι hg1.1.choose := hg1.1.choose_spec.symm
                    _ = ι hg2.1.choose := by rw [hfst]
                    _ = (e2.1 : Amb) := hg2.1.choose_spec
                · apply Subtype.ext
                  calc (e1.2 : Amb) = ι hg1.2.choose := hg1.2.choose_spec.symm
                    _ = ι hg2.2.choose := by rw [hsnd]
                    _ = (e2.2 : Amb) := hg2.2.choose_spec
          _ = ∑ e' ∈ Finset.HasAntidiagonal.antidiagonal c0,
                if goodP e' then
                  (MvPowerSeries.coeff p.1 s).coeff (qOf e').1 *
                  (MvPowerSeries.coeff p.2 t).coeff (qOf e').2
                else 0 := by
                dsimp only [goodE]
                rw [Finset.sum_filter]
          _ = ∑ e' ∈ Finset.HasAntidiagonal.antidiagonal c0,
                φ (coneBulkCoefficient data e'.1 (mon p.1, ∅) (e x)) *
                φ (coneBulkCoefficient data e'.2 (mon p.2, ∅) (e y)) := by
                refine Finset.sum_congr rfl fun e' he' => ?_
                exact (hgoodterm p hp e' he').symm
      have hLHS : (MvPowerSeries.coeff I (s * t)).coeff β =
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal I, ∑ q ∈ V,
            (MvPowerSeries.coeff p.1 s).coeff q.1 *
            (MvPowerSeries.coeff p.2 t).coeff q.2 := by
        rw [MvPowerSeries.coeff_mul, TauCeti.NovikovSeries.coeff_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        exact TauCeti.NovikovSeries.coeff_mul_eq_sum (s := V)
          (fun q hq => hV_sum q hq)
          (fun u v huv hu hv => hV_mem_support p hp u v huv hu hv)
      have hfinal : (MvPowerSeries.coeff I (s * t)).coeff β =
          ∑ e' ∈ Finset.HasAntidiagonal.antidiagonal c0, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal I,
            φ (coneBulkCoefficient data e'.1 (mon p.1, ∅) (e x)) *
            φ (coneBulkCoefficient data e'.2 (mon p.2, ∅) (e y)) := by
        rw [hLHS]
        calc
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal I, ∑ q ∈ V,
              (MvPowerSeries.coeff p.1 s).coeff q.1 *
              (MvPowerSeries.coeff p.2 t).coeff q.2
              = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal I, ∑ e' ∈ Finset.HasAntidiagonal.antidiagonal c0,
                  φ (coneBulkCoefficient data e'.1 (mon p.1, ∅) (e x)) *
                  φ (coneBulkCoefficient data e'.2 (mon p.2, ∅) (e y)) := by
                refine Finset.sum_congr rfl fun p hp => ?_
                exact hsumGoodE p hp
          _ = ∑ e' ∈ Finset.HasAntidiagonal.antidiagonal c0, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal I,
                  φ (coneBulkCoefficient data e'.1 (mon p.1, ∅) (e x)) *
                  φ (coneBulkCoefficient data e'.2 (mon p.2, ∅) (e y)) := by
                rw [Finset.sum_comm]
      rw [hRHS, ← hfinal]
    · rw [dif_neg hβ, MvPowerSeries.coeff_mul, TauCeti.NovikovSeries.coeff_sum]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [TauCeti.NovikovSeries.coeff_mul]
      refine Finset.sum_eq_zero fun q hq => ?_
      have hqmem := (Set.Finite.mem_toFinset _).mp hq
      have hqsum : q.1 + q.2 = β := hqmem.1
      have hq1 : (MvPowerSeries.coeff p.1 s).coeff q.1 ≠ 0 := hqmem.2.1
      have hq2 : (MvPowerSeries.coeff p.2 t).coeff q.2 ≠ 0 := hqmem.2.2
      have h1 : ∃ c : QW, (c : Amb) = ι q.1 := by
        by_contra h1
        have h := hnx p.1 q.1
        rw [dif_neg h1] at h
        exact hq1 h
      have h2 : ∃ c : QW, (c : Amb) = ι q.2 := by
        by_contra h2
        have h := hny p.2 q.2
        rw [dif_neg h2] at h
        exact hq2 h
      obtain ⟨c1, hc1⟩ := h1
      obtain ⟨c2, hc2⟩ := h2
      exact absurd ⟨c1 + c2, by
        calc
          ((c1 + c2 : QW) : Amb) = (c1 : Amb) + (c2 : Amb) := rfl
          _ = ι q.1 + ι q.2 := by rw [hc1, hc2]
          _ = ι (q.1 + q.2) := (map_add ι q.1 q.2).symm
          _ = ι β := by rw [hqsum]⟩ hβ

  -- Basic algebra closure.
  have zero_mem : (0 : A × S) ∈ carr := by
    change supp (0 : A) ∧ IsNovikovImage data lc m₀ ι energy hb heven (e (0 : A)) (0 : S)
    constructor
    · intro c I hc
      rw [map_zero e, map_zero (coneBulkCoefficient data c (mon I, ∅)), map_zero]
    · rw [isNI_iff]
      intro I β
      rw [map_zero (MvPowerSeries.coeff I), TauCeti.NovikovSeries.coeff_zero]
      split_ifs with h
      · rw [map_zero e, map_zero (coneBulkCoefficient data h.choose (mon I, ∅)), map_zero]
      · rfl

  have add_mem : ∀ {p q : A × S}, p ∈ carr → q ∈ carr → p + q ∈ carr := by
    intro p q hp hq
    obtain ⟨hp1, hp2⟩ := hp
    obtain ⟨hq1, hq2⟩ := hq
    change supp (p.1 + q.1) ∧
      IsNovikovImage data lc m₀ ι energy hb heven (e (p.1 + q.1)) (p.2 + q.2)
    constructor
    · intro c I hc
      rw [map_add e p.1 q.1, map_add]
      rw [map_add φ, hp1 c I hc, hq1 c I hc, add_zero]
    · rw [isNI_iff] at hp2 hq2 ⊢
      intro I β
      rw [map_add e p.1 q.1]
      rw [map_add (MvPowerSeries.coeff I) p.2 q.2, TauCeti.NovikovSeries.coeff_add,
        hp2 I β, hq2 I β]
      by_cases hβ : ∃ c : QW, (c : Amb) = ι β
      · rw [dif_pos hβ, dif_pos hβ, dif_pos hβ]
        rw [map_add, map_add φ]
      · rw [dif_neg hβ, dif_neg hβ, dif_neg hβ]
        simp

  have mul_mem : ∀ {p q : A × S}, p ∈ carr → q ∈ carr → p * q ∈ carr := by
    intro p q hp hq
    obtain ⟨hp1, hp2⟩ := hp
    obtain ⟨hq1, hq2⟩ := hq
    exact ⟨mul_supp hp1 hq1, mul_NI hp1 hq1 hp2 hq2⟩

  let toSubsemiring : Subsemiring (A × S) :=
    { toSubmonoid :=
        { carrier := carr
          one_mem' := by
            change ((1 : A), (1 : S)) ∈ carr
            simpa using const_mem 1
          mul_mem' := fun hp hq => mul_mem hp hq }
      add_mem' := fun hp hq => add_mem hp hq
      zero_mem' := zero_mem }
  let G : Subalgebra ℂ (A × S) :=
    { toSubsemiring := toSubsemiring
      algebraMap_mem' := fun r => const_mem r }
  have hGmem : ∀ x s, (x, s) ∈ G ↔
      (∀ (c : QW) (I : σ →₀ ℕ), (∀ β, (c : Amb) ≠ ι β) →
        φ (coneBulkCoefficient data c (mon I, ∅) (e x)) = 0) ∧
      IsNovikovImage data lc m₀ ι energy hb heven (e x) s := by
    intro x s
    rfl
  refine ⟨G, hGmem, ?_, ?_⟩
  · intro I β
    by_cases hβ : ∃ c : QW, (c : Amb) = ι β
    · refine ⟨coneBulkCoefficientLevel wt hβ.choose (mon I, ∅), ?_⟩
      intro x s hmem hxF
      have hNI := ((hGmem x s).mp hmem).2
      rw [isNI_iff] at hNI
      rw [hNI I β, dif_pos hβ]
      rw [coneBulkCoefficient_eq_zero_of_mem_filtration data e grading 𝒜 F hstruct
        hβ.choose (mon I, ∅) x hxF, map_zero]
    · refine ⟨0, ?_⟩
      intro x s hmem hxF
      have hNI := ((hGmem x s).mp hmem).2
      rw [isNI_iff] at hNI
      rw [hNI I β, dif_neg hβ]
  · intro x s hlim
    apply (hGmem x s).mpr
    constructor
    · intro c I hc
      let m := coneBulkCoefficientLevel wt c (mon I, ∅)
      obtain ⟨x', s', hmem', hdiff, hcoeff⟩ := hlim m I 0
      have hx' : supp x' := ((hGmem x' s').mp hmem').1
      have hx'supp := hx' c I hc
      have hvanish := coneBulkCoefficient_eq_zero_of_mem_filtration data e grading 𝒜 F hstruct
        c (mon I, ∅) (x - x') hdiff
      rw [map_sub e x x', map_sub] at hvanish
      have heq : coneBulkCoefficient data c (mon I, ∅) (e x) =
          coneBulkCoefficient data c (mon I, ∅) (e x') := sub_eq_zero.mp hvanish
      rw [heq]
      exact hx'supp
    · rw [isNI_iff]
      intro I β
      by_cases hβ : ∃ c : QW, (c : Amb) = ι β
      · let m := coneBulkCoefficientLevel wt hβ.choose (mon I, ∅)
        obtain ⟨x', s', hmem', hdiff, hcoeff⟩ := hlim m I β
        have hNI' := ((hGmem x' s').mp hmem').2
        rw [isNI_iff] at hNI'
        rw [← hcoeff, hNI' I β, dif_pos hβ, dif_pos hβ]
        have hvanish := coneBulkCoefficient_eq_zero_of_mem_filtration data e grading 𝒜 F hstruct
          hβ.choose (mon I, ∅) (x - x') hdiff
        rw [map_sub e x x', map_sub] at hvanish
        have heq : coneBulkCoefficient data hβ.choose (mon I, ∅) (e x) =
            coneBulkCoefficient data hβ.choose (mon I, ∅) (e x') := sub_eq_zero.mp hvanish
        rw [heq]
      · rw [dif_neg hβ]
        obtain ⟨x', s', hmem', hdiff, hcoeff⟩ := hlim 0 I β
        have hNI' := ((hGmem x' s').mp hmem').2
        rw [isNI_iff] at hNI'
        rw [← hcoeff, hNI' I β, dif_neg hβ]

end HodgeAtoms
