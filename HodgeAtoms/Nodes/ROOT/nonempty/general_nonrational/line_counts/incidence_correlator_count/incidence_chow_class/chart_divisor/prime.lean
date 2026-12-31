module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.chart_inc
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_section_indep_public.single_mem_cyclesOfDimension
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.RingTheory.MvPolynomial
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import TauCeti.AlgebraicGeometry.Scheme.DiscreteValuationStalk
public import TauCeti.AlgebraicGeometry.Scheme.FunctionField
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.AlgebraicGeometry.Scheme.Opens
public import TauCeti.Data.Finsupp.Weight


@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace MonoidalCategory Order
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct Classical AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms.IncidenceChowClass

attribute [local instance] MvPolynomial.gradedAlgebra

lemma chart_divisor_single_prime
    {W : Scheme.{0}} [IsIntegral W] [IsLocallyNoetherian W]
    [W.Over (Spec (CommRingCat.of ℂ))] [LocallyOfFiniteType (W ↘ Spec (CommRingCat.of ℂ))]
    {d : ℕ} (hDimW : Order.krullDim W = ((d + 1 : ℕ) : WithBot ℕ∞))
    (γ : cyclesOfDimension W (d : ℤ))
    {ι : Type} (R : ι → Type) [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)] [∀ i, IsNoetherianRing (R i)]
    (φ : ∀ i, Spec (CommRingCat.of (R i)) ⟶ W) [∀ i, IsOpenImmersion (φ i)]
    (hCov : ∀ w : W, ∃ i, w ∈ (φ i).opensRange)
    (f : ∀ i, R i) (hf_ne : ∀ i, f i ≠ 0)
    (hOrd : ∀ (i : ι) (q : Spec (CommRingCat.of (R i))),
      (γ : AlgebraicCycle W ℤ) (φ i q) =
        (Spec (CommRingCat.of (R i))).ord
          ((Spec (CommRingCat.of (R i))).germToFunctionField ⊤
            ((Scheme.ΓSpecIso (.of (R i))).inv (f i))) q)
    (hPrimeOrUnit : ∀ i, IsUnit (f i) ∨ (Ideal.span ({f i} : Set (R i))).IsPrime)
    (i₀ : ι) (hNonUnit₀ : ¬ IsUnit (f i₀))
    (z₀ : W)
    (hz₀ : ∀ i, ¬ IsUnit (f i) → ∃ q : Spec (CommRingCat.of (R i)), φ i q = z₀ ∧ f i ∈ q.asIdeal) :
    ∃ (x₀ : W) (hx₀ : x₀ ∈ pointsOfDimension W (d : ℤ)),
      γ = ⟨Function.locallyFinsuppWithin.single x₀ 1,
        HodgeAtoms.Chow.single_mem_cyclesOfDimension hx₀⟩ ∧
      (∀ (i : ι) (hnu : ¬ IsUnit (f i)),
        let p : Spec (CommRingCat.of (R i)) :=
          ⟨Ideal.span {f i}, (hPrimeOrUnit i).resolve_left hnu⟩
        φ i p = x₀ ∧
        ∀ (hAff : IsAffineOpen (φ i).opensRange),
          let eΓ : Γ(W, (φ i).opensRange) →+* R i :=
            ((φ i).appLE (φ i).opensRange ⊤ (by simp) ≫ (Scheme.ΓSpecIso (.of (R i))).hom).hom
          ((Scheme.IdealSheafData.vanishingIdeal ⟨closure {x₀}, isClosed_closure⟩).ideal
            ⟨(φ i).opensRange, hAff⟩).map eΓ = Ideal.span {f i}) ∧
      (∀ i, IsUnit (f i) → ∀ q, φ i q ∉ closure ({x₀} : Set W)) := by
  classical
  have hAlgSpec : ∀ (i : ι) (q : Spec (CommRingCat.of (R i))) (x : R i),
      haveI : q.asIdeal.IsPrime := q.isPrime
      let S := Spec (CommRingCat.of (R i))
      S.germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of (R i))).inv x) =
        algebraMap (S.presheaf.stalk q) S.functionField
          ((Spec.stalkIso (.of (R i)) q).inv (algebraMap (R i) (Localization.AtPrime q.asIdeal) x)) := by
    intro i q x
    haveI : q.asIdeal.IsPrime := q.isPrime
    intro S
    haveI : Nonempty (⊤ : S.Opens) := ⟨⟨q, trivial⟩⟩
    rw [← Scheme.algebraMap_germ_eq_germToFunctionField (X := S) (U := ⊤) (x := q) (by trivial : q ∈ (⊤ : S.Opens))]
    congr 1
    exact (congrArg (fun ψ => ψ x) (Spec.algebraMap_stalkIso_inv (R := CommRingCat.of (R i)) (x := q))).symm
  -- Helper: on any `Spec R_i` with `¬ IsUnit (f i)`, `p_i := ⟨span {f i}, _⟩` has `coheight = 1` and `ord = 1`.
  have hSpecCoh1 : ∀ (i : ι) (hnu : ¬ IsUnit (f i)),
      let p : Spec (CommRingCat.of (R i)) := ⟨Ideal.span {f i}, (hPrimeOrUnit i).resolve_left hnu⟩
      Order.coheight p = 1 ∧
      (Spec (CommRingCat.of (R i))).ord
        ((Spec (CommRingCat.of (R i))).germToFunctionField ⊤
          ((Scheme.ΓSpecIso (.of (R i))).inv (f i))) p = 1 := by
    intro i hnu p
    have hP : (Ideal.span ({f i} : Set (R i))).IsPrime := (hPrimeOrUnit i).resolve_left hnu
    have hHtLe : (Ideal.span ({f i} : Set (R i))).height ≤ 1 := by
      refine (Ideal.height_le_spanRank_toENat (Ideal.span ({f i} : Set (R i))) hP.ne_top).trans ?_
      have hsr : Submodule.spanRank (Ideal.span ({f i} : Set (R i))) ≤ 1 := by
        simpa using Submodule.spanRank_span_le_card ({f i} : Set (R i))
      exact (OrderHomClass.mono Cardinal.toENat hsr).trans (by simp)
    have hHtPos : 0 < (Ideal.span ({f i} : Set (R i))).height := by
      rw [pos_iff_ne_zero]
      intro h0
      have hMin := Ideal.height_eq_zero_iff.mp h0
      have hBot : (⊥ : Ideal (R i)) ≤ Ideal.span {f i} := bot_le
      have hEq := le_antisymm (hMin.2 ⟨Ideal.isPrime_bot, bot_le⟩ hBot) hBot
      have hf0 : f i ∈ (⊥ : Ideal (R i)) := hEq ▸ Ideal.subset_span rfl
      exact hf_ne i (Ideal.mem_bot.mp hf0)
    have hHt1 : (Ideal.span ({f i} : Set (R i))).height = 1 :=
      le_antisymm hHtLe (Order.succ_le_of_lt hHtPos)
    have hCoh1 : Order.coheight p = 1 := by
      rw [← idealHeight_eq_coheight]; exact hHt1
    refine ⟨hCoh1, ?_⟩
    -- Express `germToFunctionField` via stalk at `p` and apply `ord_algebraMap_stalk_eq_one`!
    let S := Spec (CommRingCat.of (R i))
    rw [hAlgSpec i p (f i)]
    refine TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk_eq_one hCoh1 (specializes_refl p) ?_
    have hMax : IsLocalRing.maximalIdeal (S.presheaf.stalk p) =
        Ideal.span {(Spec.stalkIso (.of (R i)) p).inv (algebraMap (R i) (Localization.AtPrime p.asIdeal) (f i))} := by
      have hMapMax : (IsLocalRing.maximalIdeal (Localization.AtPrime p.asIdeal)).map
            (Spec.stalkIso (.of (R i)) p).inv.hom =
          IsLocalRing.maximalIdeal (S.presheaf.stalk p) :=
        IsLocalRing.map_maximalIdeal_of_surjective (Spec.stalkIso (.of (R i)) p).inv.hom
          (Spec.stalkIso (.of (R i)) p).symm.commRingCatIsoToRingEquiv.surjective
      rw [← hMapMax, ← IsLocalization.AtPrime.map_eq_maximalIdeal p.asIdeal, Ideal.map_map,
        Ideal.map_span, Set.image_singleton]
      rfl
    simpa [TopCat.Presheaf.stalkSpecializes_refl] using hMax
  -- Define `x₀` from `i₀`.
  let p₀ : Spec (CommRingCat.of (R i₀)) := ⟨Ideal.span {f i₀}, (hPrimeOrUnit i₀).resolve_left hNonUnit₀⟩
  let x₀ : W := φ i₀ p₀
  have hCohX₀ : Order.coheight x₀ = 1 := by
    rw [coheight_eq_of_isOpenImmersion (φ i₀)]
    exact (hSpecCoh1 i₀ hNonUnit₀).1
  have hx₀ : x₀ ∈ pointsOfDimension W (d : ℤ) := by
    rw [mem_pointsOfDimension]
    have h := TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim ℂ x₀
    rw [hCohX₀, Scheme.topologicalKrullDim_eq_orderKrullDim, hDimW] at h
    refine ⟨d, ?_, rfl⟩
    cases hh : Order.height x₀ with
    | top =>
      rw [hh] at h
      have hTop : ((1 : ℕ∞) : WithBot ℕ∞) + ((⊤ : ℕ∞) : WithBot ℕ∞) = ((⊤ : ℕ∞) : WithBot ℕ∞) := rfl
      rw [hTop] at h
      exact absurd (WithBot.coe_injective h) (ENat.top_ne_coe (d + 1))
    | coe m =>
      rw [hh] at h
      have hm : 1 + m = d + 1 := by
        have : ((1 + m : ℕ) : WithBot ℕ∞) = ((d + 1 : ℕ) : WithBot ℕ∞) := by simpa using h
        exact_mod_cast this
      have hmd : m = d := by omega
      rw [hmd]
  -- Step 1: On EVERY non-unit chart `i`, `φ i p_i = x₀`!
  have hSamePt : ∀ (i : ι) (hnu : ¬ IsUnit (f i)),
      φ i ⟨Ideal.span {f i}, (hPrimeOrUnit i).resolve_left hnu⟩ = x₀ := by
    intro i hnu
    let p_i : Spec (CommRingCat.of (R i)) := ⟨Ideal.span {f i}, (hPrimeOrUnit i).resolve_left hnu⟩
    obtain ⟨q_i, hqi_eq, hfi_mem⟩ := hz₀ i hnu
    obtain ⟨q₀, hq₀_eq, -⟩ := hz₀ i₀ hNonUnit₀
    have hsp_i : p_i ⤳ q_i :=
      (PrimeSpectrum.le_iff_specializes p_i q_i).mp
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hfi_mem))
    have hspW : φ i p_i ⤳ z₀ := hqi_eq ▸ hsp_i.map (φ i).continuous
    -- Since `z₀ = φ i₀ q₀ ∈ (φ i₀).opensRange` (open), `φ i p_i ∈ (φ i₀).opensRange`!
    have hMem0 : φ i p_i ∈ (φ i₀).opensRange :=
      hspW.mem_open (φ i₀).opensRange.isOpen (hq₀_eq ▸ Set.mem_range_self q₀)
    obtain ⟨p', hp'⟩ := hMem0
    have hOrd1 : (Spec (CommRingCat.of (R i₀))).ord
        ((Spec (CommRingCat.of (R i₀))).germToFunctionField ⊤
          ((Scheme.ΓSpecIso (.of (R i₀))).inv (f i₀))) p' = 1 := by
      rw [← hOrd i₀ p', hp', hOrd i p_i]
      exact (hSpecCoh1 i hnu).2
    have hCohP' : Order.coheight p' = 1 := by
      rw [← coheight_eq_of_isOpenImmersion (φ i₀), hp', coheight_eq_of_isOpenImmersion (φ i)]
      exact (hSpecCoh1 i hnu).1
    -- Since `ord_{p'}(f i₀) = 1 ≠ 0`, `f i₀ ∈ p'.asIdeal`!
    have hf₀_mem : f i₀ ∈ p'.asIdeal := by
      by_contra hnot
      let S := Spec (CommRingCat.of (R i₀))
      haveI : p'.asIdeal.IsPrime := p'.isPrime
      have hUnit : IsUnit ((Spec.stalkIso (.of (R i₀)) p').inv
          (algebraMap (R i₀) (Localization.AtPrime p'.asIdeal) (f i₀))) :=
        (IsLocalization.map_units (Localization.AtPrime p'.asIdeal) (⟨f i₀, hnot⟩ : p'.asIdeal.primeCompl)).map
          (Spec.stalkIso (.of (R i₀)) p').inv.hom
      have hOrd0 : S.ord (S.germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of (R i₀))).inv (f i₀))) p' = 0 := by
        rw [hAlgSpec i₀ p' (f i₀),
          TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk_eq_zero_iff hCohP' (specializes_refl p')
            hUnit.ne_zero]
        simpa [TopCat.Presheaf.stalkSpecializes_refl, IsLocalRing.mem_maximalIdeal] using hUnit
      rw [hOrd0] at hOrd1
      exact absurd hOrd1 (by decide)
    have hp'_eq : p' = p₀ := by
      apply PrimeSpectrum.ext
      have hle : p₀.asIdeal ≤ p'.asIdeal := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf₀_mem)
      have hHt0 : p₀.asIdeal.height = 1 := by rw [idealHeight_eq_coheight]; exact (hSpecCoh1 i₀ hNonUnit₀).1
      have hHt' : p'.asIdeal.height = 1 := by rw [idealHeight_eq_coheight]; exact hCohP'
      by_contra hne
      have hlt : p₀.asIdeal < p'.asIdeal := lt_of_le_of_ne hle (fun h => hne h.symm)
      haveI : p₀.asIdeal.IsPrime := p₀.isPrime
      haveI : p'.asIdeal.IsPrime := p'.isPrime
      have hltHt : p₀.asIdeal.height < p'.asIdeal.height :=
        Ideal.height_strict_mono_of_isPrime hlt
      rw [hHt0, hHt'] at hltHt
      exact lt_irrefl _ hltHt
    rw [← hp', hp'_eq]
  -- Step 2: Prove `γ = single x₀ 1`!
  have hGamma : γ = ⟨Function.locallyFinsuppWithin.single x₀ 1,
      HodgeAtoms.Chow.single_mem_cyclesOfDimension hx₀⟩ := by
    apply Subtype.ext
    ext w
    rw [Function.locallyFinsuppWithin.single_apply]
    obtain ⟨i, q, rfl⟩ := hCov w
    rw [hOrd i q]
    by_cases hEq : φ i q = x₀
    · rw [ite_eq_left hEq]
      by_cases hnu : IsUnit (f i)
      · -- Impossible: `γ x₀ = 1` on chart `i₀`, while `ord (unit) = 0`!
        have h1 : (γ : AlgebraicCycle W ℤ) x₀ = 1 := by
          dsimp only [x₀]; rw [hOrd i₀ p₀]; exact (hSpecCoh1 i₀ hNonUnit₀).2
        have h0 : (Spec (CommRingCat.of (R i))).ord
            ((Spec (CommRingCat.of (R i))).germToFunctionField ⊤
              ((Scheme.ΓSpecIso (.of (R i))).inv (f i))) q = 0 :=
          Scheme.ord_of_isUnit (hnu.map (Scheme.ΓSpecIso (.of (R i))).inv.hom) (by trivial : q ∈ ⊤)
        rw [← hEq, hOrd i q, h0] at h1
        exact absurd h1 (by decide)
      · have hqi : q = ⟨Ideal.span {f i}, (hPrimeOrUnit i).resolve_left hnu⟩ :=
          (φ i).isOpenEmbedding.injective (hEq.trans (hSamePt i hnu).symm)
        rw [hqi]
        exact (hSpecCoh1 i hnu).2
    · rw [ite_eq_right hEq]
      by_cases hCoh : Order.coheight q = 1
      · by_cases hnu : IsUnit (f i)
        · exact Scheme.ord_of_isUnit (hnu.map (Scheme.ΓSpecIso (.of (R i))).inv.hom) (by trivial : q ∈ ⊤)
        · -- `q ≠ p_i` and `height q = 1`, so `f i ∉ q.asIdeal`, hence `ord = 0`!
          let p_i : Spec (CommRingCat.of (R i)) := ⟨Ideal.span {f i}, (hPrimeOrUnit i).resolve_left hnu⟩
          have hqne : q ≠ p_i := fun h => hEq (by rw [h]; exact hSamePt i hnu)
          have hfnot : f i ∉ q.asIdeal := by
            intro hfmem
            have hle : p_i.asIdeal ≤ q.asIdeal := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hfmem)
            have hlt : p_i.asIdeal < q.asIdeal := lt_of_le_of_ne hle (fun h => hqne (PrimeSpectrum.ext h.symm))
            have hHt1 : p_i.asIdeal.height = 1 := by rw [idealHeight_eq_coheight]; exact (hSpecCoh1 i hnu).1
            have hHtq : q.asIdeal.height = 1 := by rw [idealHeight_eq_coheight]; exact hCoh
            haveI : p_i.asIdeal.IsPrime := p_i.isPrime
            haveI : q.asIdeal.IsPrime := q.isPrime
            have hltHt := Ideal.height_strict_mono_of_isPrime hlt
            rw [hHt1, hHtq] at hltHt
            exact lt_irrefl _ hltHt
          let S := Spec (CommRingCat.of (R i))
          haveI : q.asIdeal.IsPrime := q.isPrime
          have hUnit : IsUnit ((Spec.stalkIso (.of (R i)) q).inv
              (algebraMap (R i) (Localization.AtPrime q.asIdeal) (f i))) :=
            (IsLocalization.map_units (Localization.AtPrime q.asIdeal) (⟨f i, hfnot⟩ : q.asIdeal.primeCompl)).map
              (Spec.stalkIso (.of (R i)) q).inv.hom
          rw [hAlgSpec i q (f i),
            TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk_eq_zero_iff hCoh (specializes_refl q)
              hUnit.ne_zero]
          simpa [TopCat.Presheaf.stalkSpecializes_refl, IsLocalRing.mem_maximalIdeal] using hUnit
      · exact Scheme.ord_eq_zero_of_coheight_neq_one hCoh _
  -- Step 3: Vanishing ideal on non-unit charts & disjointness on unit charts!
  refine ⟨x₀, hx₀, hGamma, fun i hnu => ⟨hSamePt i hnu, fun hAff => ?_⟩, fun i hu q hmem => ?_⟩
  · -- Vanishing ideal of `closure {x₀}` on `(φ i).opensRange` corresponds to `Ideal.span {f i}`!
    let p_i : Spec (CommRingCat.of (R i)) := ⟨Ideal.span {f i}, (hPrimeOrUnit i).resolve_left hnu⟩
    have hpi_eq : φ i p_i = x₀ := hSamePt i hnu
    rw [← hpi_eq]
    exact openImmersion_vanishingIdeal_closure_singleton (φ i) hAff p_i (by simp)
  · -- Unit chart `IsUnit (f i)`: if `φ i q ∈ closure {x₀}`, then `x₀ ∈ (φ i).opensRange` (open!),
    -- so `x₀ = φ i q'` with `γ x₀ = ord_{q'}(unit) = 0 ≠ 1`, contradiction!
    have hx₀Mem : x₀ ∈ (φ i).opensRange :=
      (specializes_iff_mem_closure.mpr hmem).mem_open (φ i).opensRange.isOpen (Set.mem_range_self q)
    obtain ⟨q', hq'⟩ := hx₀Mem
    have h1 : (γ : AlgebraicCycle W ℤ) x₀ = 1 := by
      dsimp only [x₀]; rw [hOrd i₀ p₀]; exact (hSpecCoh1 i₀ hNonUnit₀).2
    have h0 : (Spec (CommRingCat.of (R i))).ord
        ((Spec (CommRingCat.of (R i))).germToFunctionField ⊤
          ((Scheme.ΓSpecIso (.of (R i))).inv (f i))) q' = 0 :=
      Scheme.ord_of_isUnit (hu.map (Scheme.ΓSpecIso (.of (R i))).inv.hom) (by trivial : q' ∈ ⊤)
    rw [← hq', hOrd i q', h0] at h1
    exact absurd h1 (by decide)

/-- Helper: in a polynomial ring `MvPolynomial (Fin 5) B` over an integral domain `B`, an element
`g * X i + rest` with `IsUnit g` and `rest` not involving `X i` generates a prime ideal. -/
lemma isPrime_span_linear_mvPoly
    {B : Type} [CommRing B] [IsDomain B] (i : Fin 5)
    (g : B) (hg : IsUnit g) (rest : MvPolynomial (Fin 5) B)
    (hIndep : ∀ d ∈ rest.support, d i = 0) :
    (Ideal.span ({MvPolynomial.C g * MvPolynomial.X i + rest} : Set (MvPolynomial (Fin 5) B))).IsPrime := by
  classical
  -- Construct `φ : MvPolynomial (Fin 5) B →ₐ[B] MvPolynomial {j : Fin 5 // j ≠ i} B`
  -- sending `X j ↦ X ⟨j, _⟩` for `j ≠ i` and `X i ↦ -(g⁻¹) * rest'`, where `rest'` is `rest` in the remaining variables!
  obtain ⟨u, rfl⟩ := hg
  let drop : MvPolynomial (Fin 5) B →ₐ[B] MvPolynomial {j : Fin 5 // j ≠ i} B :=
    MvPolynomial.aeval (fun j : Fin 5 => if hj : j = i then 0 else MvPolynomial.X ⟨j, hj⟩)
  let lift : MvPolynomial {j : Fin 5 // j ≠ i} B →ₐ[B] MvPolynomial (Fin 5) B :=
    MvPolynomial.rename Subtype.val
  have hLiftDropRest : lift (drop rest) = rest := by
    rw [rest.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [MvPolynomial.monomial_eq, map_mul, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      MvPolynomial.rename_C, map_finsuppProd, map_finsuppProd]
    congr 1
    refine Finsupp.prod_congr fun j hj => ?_
    have hji : j ≠ i := fun h => by subst h; exact Finsupp.mem_support_iff.mp hj (hIndep d hd)
    simp [drop, lift, hji]
  let φ : MvPolynomial (Fin 5) B →ₐ[B] MvPolynomial {j : Fin 5 // j ≠ i} B :=
    MvPolynomial.aeval (fun j : Fin 5 =>
      if hj : j = i then -(MvPolynomial.C ((u⁻¹ : Bˣ) : B) * drop rest) else MvPolynomial.X ⟨j, hj⟩)
  have hφ_lift : ∀ q : MvPolynomial {j : Fin 5 // j ≠ i} B, φ (lift q) = q := by
    intro q
    change (φ.comp lift) q = AlgHom.id B _ q
    congr 1; apply MvPolynomial.algHom_ext; intro ⟨j, hj⟩
    simp [φ, lift, hj]
  have hφ_rest : φ rest = drop rest := by
    conv_lhs => rw [← hLiftDropRest]
    exact hφ_lift (drop rest)
  have hKer : RingHom.ker φ.toRingHom =
      Ideal.span ({MvPolynomial.C (u : B) * MvPolynomial.X i + rest} : Set (MvPolynomial (Fin 5) B)) := by
    let lin := MvPolynomial.C (u : B) * MvPolynomial.X i + rest
    apply le_antisymm
    · intro p hp
      -- By induction on `p`'s degree in `X i` (using `p = lift (φ p) mod (lin)`):
      -- Prove `∀ p, p - lift (φ p) ∈ Ideal.span {lin}`!
      have hMod : ∀ q : MvPolynomial (Fin 5) B, q - lift (φ q) ∈ Ideal.span ({lin} : Set _) := by
        intro q
        induction q using MvPolynomial.induction_on with
        | C c => simp [φ, lift]
        | add q₁ q₂ h₁ h₂ =>
          have : (q₁ + q₂) - lift (φ (q₁ + q₂)) = (q₁ - lift (φ q₁)) + (q₂ - lift (φ q₂)) := by
            simp only [map_add]; ring
          rw [this]; exact Ideal.add_mem _ h₁ h₂
        | mul_X q j hq =>
          have hSplit : q * MvPolynomial.X j - lift (φ (q * MvPolynomial.X j)) =
              (q - lift (φ q)) * MvPolynomial.X j +
                lift (φ q) * (MvPolynomial.X j - lift (φ (MvPolynomial.X j))) := by
            simp only [map_mul]; ring
          rw [hSplit]
          refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hq) (Ideal.mul_mem_left _ _ ?_)
          by_cases hj : j = i
          · subst j
            have hXi : MvPolynomial.X i - lift (φ (MvPolynomial.X i)) = MvPolynomial.C ((u⁻¹ : Bˣ) : B) * lin := by
              simp only [φ, MvPolynomial.aeval_X, ↓reduceDIte, map_neg, map_mul, lift, MvPolynomial.rename_C,
                hLiftDropRest, lin]
              rw [mul_add, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
              ring
            rw [hXi]
            exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
          · simp [φ, lift, hj]
      have h0 : φ p = 0 := hp
      have hm := hMod p
      rwa [h0, map_zero, sub_zero] at hm
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      change φ (MvPolynomial.C (u : B) * MvPolynomial.X i + rest) = 0
      rw [map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, hφ_rest]
      simp only [φ, MvPolynomial.aeval_X, ↓reduceDIte, mul_neg, ← mul_assoc, ← map_mul,
        Units.mul_inv, map_one, one_mul, neg_add_cancel]
  rw [← hKer]
  exact RingHom.ker_isPrime φ.toRingHom

/-- If `Ideal.span {f}` is prime in `B`, then `Ideal.span {MvPolynomial.C f}` is prime in
`MvPolynomial (Fin 5) B`. -/
lemma isPrime_span_C_mvPoly {B : Type} [CommRing B] (f : B)
    (hf : (Ideal.span ({f} : Set B)).IsPrime) :
    (Ideal.span ({MvPolynomial.C f} : Set (MvPolynomial (Fin 5) B))).IsPrime := by
  haveI : IsDomain (B ⧸ Ideal.span ({f} : Set B)) := Ideal.Quotient.isDomain _
  have h := RingHom.ker_isPrime
    (MvPolynomial.map (σ := Fin 5) (Ideal.Quotient.mk (Ideal.span ({f} : Set B))))
  rwa [MvPolynomial.ker_map, Ideal.mk_ker, Ideal.map_span, Set.image_singleton] at h

end HodgeAtoms.IncidenceChowClass
end
end
