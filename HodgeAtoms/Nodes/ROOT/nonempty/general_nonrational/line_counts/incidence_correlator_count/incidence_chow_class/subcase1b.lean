module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.unit_trivialization
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.Basic
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.GroupTheory.Complement
public import Mathlib.Order.SuccPred.Int
public import Mathlib.RingTheory.Coalgebra.Basic
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.LocalProperties.Projective
public import Mathlib.RingTheory.MvPolynomial
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.Topology.AlexandrovDiscrete
public import TauCeti.AlgebraicGeometry.Scheme.DiscreteValuationStalk
public import TauCeti.AlgebraicGeometry.Scheme.FunctionField
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.AlgebraicGeometry.Scheme.Opens
public import TauCeti.Data.Finsupp.Weight
import TauCeti.RingTheory.LocalRing.Basic

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace MonoidalCategory Order
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct Classical AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms.IncidenceChowClass

attribute [local instance] MvPolynomial.gradedAlgebra

lemma subcase1b_local_algebra
    {S : Type} [CommRing S] [IsDomain S] [IsNoetherianRing S]
    {q : Spec (CommRingCat.of S)} [q.asIdeal.IsPrime] {f₁S f₀S : S}
    (hCohQ : Order.coheight q = 2)
    {K : Type} [CommRing K] [IsLocalRing K]
    (hMaxK : IsLocalRing.maximalIdeal K = ⊥)
    (eStalkI0 : (Localization.AtPrime q.asIdeal ⧸
        Ideal.span ({Localization.mk f₁S (1 : q.asIdeal.primeCompl),
          Localization.mk f₀S (1 : q.asIdeal.primeCompl)} :
          Set (Localization.AtPrime q.asIdeal))) ≃+* K) :
    let X : Scheme := Spec (CommRingCat.of S)
    ∃ (qPa : X),
      letI : qPa.asIdeal.IsPrime := qPa.isPrime
      letI : IsDomain (S ⧸ qPa.asIdeal) := Ideal.Quotient.isDomain qPa.asIdeal
      let XZ : Scheme := Spec (CommRingCat.of (S ⧸ qPa.asIdeal))
      qPa.asIdeal ≤ q.asIdeal ∧
      X.ord (X.germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of S)).inv f₁S)) qPa = 1 ∧
      (∀ (qZ₀ : XZ),
        qZ₀.asIdeal = q.asIdeal.map (Ideal.Quotient.mk qPa.asIdeal) →
        Order.coheight qZ₀ = 1 →
        XZ.ord (XZ.germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of (S ⧸ qPa.asIdeal))).inv
            (Ideal.Quotient.mk qPa.asIdeal f₀S))) qZ₀ = 1) ∧
      (∀ (qw : X),
        qw.asIdeal ≤ q.asIdeal → Order.coheight qw = 1 → f₁S ∈ qw.asIdeal → qw = qPa) := by
  intro X
  haveI : q.asIdeal.IsPrime := q.isPrime
  have hDimA0 : ringKrullDim (CommRingCat.of (Localization.AtPrime q.asIdeal)) = 2 := by
    have h1 := ringKrullDim_eq_of_ringEquiv (Spec.stalkIso (.of S) q).commRingCatIsoToRingEquiv
    rw [← h1, ringKrullDim_stalk_eq_coheight, hCohQ]; rfl
  haveI : IsDomain (CommRingCat.of (Localization.AtPrime q.asIdeal)) :=
    IsLocalization.isDomain_localization q.asIdeal.primeCompl_le_nonZeroDivisors
  haveI : IsNoetherianRing (CommRingCat.of (Localization.AtPrime q.asIdeal)) :=
    IsLocalization.isNoetherianRing q.asIdeal.primeCompl _ inferInstance
  haveI : IsLocalRing (CommRingCat.of (Localization.AtPrime q.asIdeal)) :=
    Localization.AtPrime.isLocalRing q.asIdeal
  refine (fun (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsLocalRing A]
      [Algebra S A] [IsLocalization q.asIdeal.primeCompl A]
      (aLoc bLoc : A) (haLoc : aLoc = algebraMap S A f₁S) (hbLoc : bLoc = algebraMap S A f₀S)
      (hDimA : ringKrullDim A = 2)
      (eStalkI : (A ⧸ Ideal.span ({aLoc, bLoc} : Set A)) ≃+* K) => ?_)
    (CommRingCat.of (Localization.AtPrime q.asIdeal))
    (Localization.mk f₁S (1 : q.asIdeal.primeCompl)) (Localization.mk f₀S (1 : q.asIdeal.primeCompl))
    (Localization.mk_one_eq_algebraMap f₁S) (Localization.mk_one_eq_algebraMap f₀S)
    hDimA0 eStalkI0
  have hMaxEq : Ideal.span ({aLoc, bLoc} : Set A) = IsLocalRing.maximalIdeal A := by
    apply IsLocalRing.eq_maximalIdeal
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    refine ⟨⟨eStalkI.symm 0, eStalkI.symm 1, fun h => zero_ne_one (eStalkI.symm.injective h)⟩,
      mul_comm, fun {x} hx => ?_⟩
    have hx' : eStalkI x ≠ 0 := fun h => hx (eStalkI.injective (h.trans (map_zero eStalkI).symm))
    have hxNotMax : eStalkI x ∉ IsLocalRing.maximalIdeal K := by
      rw [hMaxK, Ideal.mem_bot]; exact hx'
    obtain ⟨y, hy⟩ := (IsLocalRing.notMem_maximalIdeal.mp hxNotMax).exists_right_inv
    exact ⟨eStalkI.symm y, eStalkI.injective (by rw [map_mul, RingEquiv.apply_symm_apply, map_one]; exact hy)⟩
  obtain ⟨ha0, hPrimeA, hUniq, ⟨hLocB, hMaxB, -⟩⟩ := two_dim_local_domain_reg_pair hDimA hMaxEq
  let P_a : Ideal S := (Ideal.span ({aLoc} : Set A)).comap (algebraMap S A)
  have hPa_prime : P_a.IsPrime := hPrimeA.comap _
  haveI : P_a.IsPrime := hPa_prime
  have hf1_Pa : f₁S ∈ P_a := by
    change algebraMap S A f₁S ∈ Ideal.span ({aLoc} : Set A)
    rw [← haLoc]; exact Ideal.subset_span rfl
  have hPa_le_q : P_a ≤ q.asIdeal := fun x hx => by
    by_contra hnot
    have hUnit : IsUnit (algebraMap S A x) := IsLocalization.map_units A (⟨x, hnot⟩ : q.asIdeal.primeCompl)
    exact hPrimeA.ne_top (Ideal.eq_top_of_isUnit_mem _ hx hUnit)
  let qPa : X := ⟨P_a, hPa_prime⟩
  have hMapComap : ∀ I : Ideal A, (I.comap (algebraMap S A)).map (algebraMap S A) = I := fun I =>
    le_antisymm Ideal.map_comap_le fun x hx => by
      obtain ⟨⟨a, ⟨s, hs⟩⟩, has⟩ := IsLocalization.surj q.asIdeal.primeCompl x
      have ha : a ∈ I.comap (algebraMap S A) := by
        change algebraMap S A a ∈ I; rw [← has]; exact Ideal.mul_mem_right _ _ hx
      obtain ⟨u, hu⟩ := IsLocalization.map_units A (⟨s, hs⟩ : q.asIdeal.primeCompl)
      have hxEq : x = algebraMap S A a * ((u⁻¹ : Aˣ) : A) := by
        rw [← has, ← hu, mul_assoc, Units.mul_inv, mul_one]
      rw [hxEq]; exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ha)
  have hPaH : P_a.height = Order.height (⟨P_a, hPa_prime⟩ : PrimeSpectrum S) :=
    PrimeSpectrum.height_eq_orderHeight (⟨P_a, hPa_prime⟩ : PrimeSpectrum S)
  have hPaAH : (Ideal.span ({aLoc} : Set A)).height =
      Order.height (⟨Ideal.span ({aLoc} : Set A), hPrimeA⟩ : PrimeSpectrum A) :=
    PrimeSpectrum.height_eq_orderHeight (⟨Ideal.span ({aLoc} : Set A), hPrimeA⟩ : PrimeSpectrum A)
  have hPa_ht : P_a.height = 1 := by
    apply le_antisymm
    · have hPaA_ht : (Ideal.span ({aLoc} : Set A)).height ≤ 1 := by
        have h1 := Ideal.height_le_spanRank_toENat (Ideal.span ({aLoc} : Set A)) hPrimeA.ne_top
        have hsr : Submodule.spanRank (Ideal.span ({aLoc} : Set A)) ≤ 1 := by
          simpa using Submodule.spanRank_span_le_card ({aLoc} : Set A)
        exact h1.trans ((OrderHomClass.mono Cardinal.toENat hsr).trans (by simp))
      rw [hPaH]
      refine Order.height_le fun c hcTop => ?_
      have hMapPrime : ∀ k : Fin (c.length + 1), (c k).asIdeal ≤ q.asIdeal := fun k =>
        (show (c k).asIdeal ≤ (c.last).asIdeal from c.monotone (Fin.le_last k)).trans
          ((congrArg PrimeSpectrum.asIdeal hcTop).le.trans hPa_le_q)
      have hMapDisj : ∀ k : Fin (c.length + 1),
          Disjoint (q.asIdeal.primeCompl : Set S) ((c k).asIdeal : Set S) := fun k =>
        Set.disjoint_left.mpr fun _ hx1 hx2 => hx1 (hMapPrime k hx2)
      let cA : LTSeries (PrimeSpectrum A) :=
        { length := c.length
          toFun := fun k => ⟨(c k).asIdeal.map (algebraMap S A),
            IsLocalization.isPrime_of_isPrime_disjoint q.asIdeal.primeCompl A _ (c k).isPrime (hMapDisj k)⟩
          step := fun k => by
            have hlt : (c k.castSucc).asIdeal < (c k.succ).asIdeal := c.step k
            show (c k.castSucc).asIdeal.map (algebraMap S A) < (c k.succ).asIdeal.map (algebraMap S A)
            refine lt_of_le_of_ne (Ideal.map_mono hlt.le) fun heq => hlt.ne ?_
            have hc1 := IsLocalization.under_map_of_isPrime_disjoint q.asIdeal.primeCompl A
              (c k.castSucc).isPrime (hMapDisj k.castSucc)
            have hc2 := IsLocalization.under_map_of_isPrime_disjoint q.asIdeal.primeCompl A
              (c k.succ).isPrime (hMapDisj k.succ)
            rw [← hc1, heq, hc2] }
      have hcATop : cA.last = ⟨Ideal.span ({aLoc} : Set A), hPrimeA⟩ := by
        apply PrimeSpectrum.ext
        change (c.last).asIdeal.map (algebraMap S A) = Ideal.span {aLoc}
        rw [hcTop]
        exact hMapComap (Ideal.span {aLoc})
      exact (Order.length_le_height (p := cA) hcATop.le).trans (by rw [← hPaAH]; exact hPaA_ht)
    · have hf1_ne0 : f₁S ≠ 0 := fun h0 => ha0 (by rw [haLoc, h0, map_zero])
      have hbot_lt : (⊥ : PrimeSpectrum S) < ⟨P_a, hPa_prime⟩ :=
        lt_of_le_of_ne bot_le fun h => hf1_ne0 (by
          have hEq : (⊥ : Ideal S) = P_a := congrArg PrimeSpectrum.asIdeal h
          exact Ideal.mem_bot.mp (hEq ▸ hf1_Pa))
      rw [hPaH]
      let c : LTSeries (PrimeSpectrum S) :=
        { length := 1, toFun := ![⊥, ⟨P_a, hPa_prime⟩], step := fun k => by fin_cases k; exact hbot_lt }
      exact Order.length_le_height (p := c) (le_refl _)
  haveI : IsDomain (S ⧸ P_a) := Ideal.Quotient.isDomain P_a
  refine ⟨qPa, hPa_le_q, ?_, ?_, ?_⟩
  · have hCohPa : Order.coheight qPa = 1 := by rw [← idealHeight_eq_coheight (.of S) qPa]; exact hPa_ht
    have hMaxLoc : ∀ (L : Type) [CommRing L] [IsLocalRing L] [Algebra S L]
        [IsLocalization P_a.primeCompl L],
        IsLocalRing.maximalIdeal L = Ideal.span {algebraMap S L f₁S} := by
      intro L _ _ _ _
      apply le_antisymm
      · intro z hz
        obtain ⟨⟨x, ⟨t, ht⟩⟩, hzt⟩ := IsLocalization.surj P_a.primeCompl z
        have hxPa : x ∈ P_a := by
          by_contra hnot
          have hUx : IsUnit (algebraMap S L x) := IsLocalization.map_units L (⟨x, hnot⟩ : P_a.primeCompl)
          rw [← hzt] at hUx
          exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top
            (Ideal.eq_top_of_isUnit_mem _ hz (isUnit_of_mul_isUnit_left hUx))
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hxPa
        obtain ⟨⟨u, ⟨s', hs'⟩⟩, hcs⟩ := IsLocalization.surj q.asIdeal.primeCompl c
        have hEqA : algebraMap S A (s' * x) = algebraMap S A (u * f₁S) := by
          rw [map_mul, map_mul, hc, ← haLoc]
          calc algebraMap S A s' * (aLoc * c) = aLoc * (c * algebraMap S A s') := by ring
            _ = aLoc * algebraMap S A u := by rw [hcs]
            _ = algebraMap S A u * aLoc := mul_comm _ _
        have hEqS : s' * x = u * f₁S :=
          IsLocalization.injective A q.asIdeal.primeCompl_le_nonZeroDivisors hEqA
        have hs'Pa : s' ∈ P_a.primeCompl := fun h => hs' (hPa_le_q h)
        have hUst : IsUnit (algebraMap S L (s' * t)) :=
          IsLocalization.map_units L (⟨s' * t, hPa_prime.mul_notMem hs'Pa ht⟩ : P_a.primeCompl)
        obtain ⟨v, hv⟩ := hUst
        have hzEq : z = ((v⁻¹ : Lˣ) : L) * algebraMap S L u * algebraMap S L f₁S := by
          calc z = ((v⁻¹ : Lˣ) : L) * ((v : L) * z) := by rw [← mul_assoc, Units.inv_mul, one_mul]
            _ = ((v⁻¹ : Lˣ) : L) * (algebraMap S L (s' * t) * z) := by rw [hv]
            _ = ((v⁻¹ : Lˣ) : L) * (algebraMap S L s' * (z * algebraMap S L t)) := by rw [map_mul]; ring
            _ = ((v⁻¹ : Lˣ) : L) * algebraMap S L (s' * x) := by rw [hzt, ← map_mul]
            _ = ((v⁻¹ : Lˣ) : L) * algebraMap S L u * algebraMap S L f₁S := by rw [hEqS, map_mul, mul_assoc]
        rw [hzEq]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      · rw [Ideal.span_singleton_le_iff_mem, ← IsLocalization.AtPrime.map_eq_maximalIdeal P_a]
        exact Ideal.mem_map_of_mem _ hf1_Pa
    haveI : IsLocalRing (CommRingCat.of (Localization.AtPrime P_a)) :=
      Localization.AtPrime.isLocalRing P_a
    have hMaxLocPa := hMaxLoc (CommRingCat.of (Localization.AtPrime P_a))
    have hMaxStalk : IsLocalRing.maximalIdeal (X.presheaf.stalk qPa) =
        Ideal.span {(Spec.stalkIso (.of S) qPa).inv (algebraMap S (Localization.AtPrime P_a) f₁S)} := by
      have hImg := IsLocalRing.map_maximalIdeal_of_surjective (Spec.stalkIso (.of S) qPa).inv.hom
        (Spec.stalkIso (.of S) qPa).symm.commRingCatIsoToRingEquiv.surjective
      rw [← hImg, hMaxLocPa, Ideal.map_span, Set.image_singleton]
    have hGermEq : X.germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of S)).inv f₁S) =
        algebraMap (X.presheaf.stalk qPa) X.functionField
          ((Spec.stalkIso (.of S) qPa).inv (algebraMap S (Localization.AtPrime P_a) f₁S)) := by
      haveI : Nonempty (⊤ : X.Opens) := ⟨⟨qPa, trivial⟩⟩
      rw [← Scheme.algebraMap_germ_eq_germToFunctionField (X := X) (U := ⊤) (x := qPa) (by trivial : qPa ∈ (⊤ : X.Opens))]
      congr 1
      exact (congrArg (fun ψ => ψ f₁S) (Spec.algebraMap_stalkIso_inv (R := CommRingCat.of S) (x := qPa))).symm
    rw [hGermEq,
      TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk_eq_one hCohPa (specializes_refl qPa)]
    simpa [TopCat.Presheaf.stalkSpecializes_refl] using hMaxStalk
  · intro qZ₀ hqZ₀ hCohZ₀
    haveI : qZ₀.asIdeal.IsPrime := qZ₀.isPrime
    let XZ : Scheme := Spec (CommRingCat.of (S ⧸ P_a))
    let B := A ⧸ Ideal.span ({aLoc} : Set A)
    let πB : A →+* B := Ideal.Quotient.mk (Ideal.span ({aLoc} : Set A))
    let toB0 : S ⧸ P_a →+* B :=
      Ideal.Quotient.lift P_a (πB.comp (algebraMap S A)) (fun x hx =>
        Ideal.Quotient.eq_zero_iff_mem.mpr hx)
    have hMaxLocZ : ∀ (LZ : Type) [CommRing LZ] [IsLocalRing LZ] [Algebra (S ⧸ P_a) LZ]
        [IsLocalization qZ₀.asIdeal.primeCompl LZ],
        IsLocalRing.maximalIdeal LZ = Ideal.span {algebraMap (S ⧸ P_a) LZ (Ideal.Quotient.mk P_a f₀S)} := by
      intro LZ _ _ _ _
      let toB : LZ →+* B :=
        IsLocalization.lift (M := qZ₀.asIdeal.primeCompl) (S := LZ) (g := toB0) (fun ⟨y, hy⟩ => by
          obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
          have hxNotQ : x ∉ q.asIdeal := fun hxq => hy (hqZ₀ ▸ Ideal.mem_map_of_mem _ hxq)
          exact (IsLocalization.map_units A (⟨x, hxNotQ⟩ : q.asIdeal.primeCompl)).map πB)
      have htoB_bij : Function.Bijective toB := by
        constructor
        · intro z₁ z₂ hz
          obtain ⟨⟨y₁, ⟨t₁, ht₁⟩⟩, hz₁⟩ := IsLocalization.surj qZ₀.asIdeal.primeCompl z₁
          obtain ⟨⟨y₂, ⟨t₂, ht₂⟩⟩, hz₂⟩ := IsLocalization.surj qZ₀.asIdeal.primeCompl z₂
          obtain ⟨x₁, rfl⟩ := Ideal.Quotient.mk_surjective y₁
          obtain ⟨x₂, rfl⟩ := Ideal.Quotient.mk_surjective y₂
          obtain ⟨s₁', rfl⟩ := Ideal.Quotient.mk_surjective t₁
          obtain ⟨s₂', rfl⟩ := Ideal.Quotient.mk_surjective t₂
          change z₁ * algebraMap (S ⧸ P_a) LZ (Ideal.Quotient.mk P_a s₁') =
            algebraMap (S ⧸ P_a) LZ (Ideal.Quotient.mk P_a x₁) at hz₁
          change z₂ * algebraMap (S ⧸ P_a) LZ (Ideal.Quotient.mk P_a s₂') =
            algebraMap (S ⧸ P_a) LZ (Ideal.Quotient.mk P_a x₂) at hz₂
          have hEqB : toB0 (Ideal.Quotient.mk P_a (x₁ * s₂' - x₂ * s₁')) = 0 := by
            have h1 := congrArg toB hz₁; have h2 := congrArg toB hz₂
            rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at h1 h2
            rw [map_sub, map_mul, map_mul, map_sub, map_mul, map_mul, ← h1, ← h2, hz]; ring
          have hMemSpan : algebraMap S A (x₁ * s₂' - x₂ * s₁') ∈ Ideal.span ({aLoc} : Set A) :=
            Ideal.Quotient.eq_zero_iff_mem.mp hEqB
          have hMemPa : x₁ * s₂' - x₂ * s₁' ∈ P_a := hMemSpan
          have hEqQ : Ideal.Quotient.mk P_a x₁ * Ideal.Quotient.mk P_a s₂' =
              Ideal.Quotient.mk P_a x₂ * Ideal.Quotient.mk P_a s₁' :=
            sub_eq_zero.mp (by rw [← map_mul, ← map_mul, ← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hMemPa)
          have hU : IsUnit (algebraMap (S ⧸ P_a) LZ
              (Ideal.Quotient.mk P_a s₁' * Ideal.Quotient.mk P_a s₂')) :=
            IsLocalization.map_units LZ (⟨_, qZ₀.isPrime.mul_notMem ht₁ ht₂⟩ : qZ₀.asIdeal.primeCompl)
          apply hU.mul_right_cancel
          calc z₁ * algebraMap (S ⧸ P_a) LZ (Ideal.Quotient.mk P_a s₁' * Ideal.Quotient.mk P_a s₂')
              = (z₁ * algebraMap (S ⧸ P_a) LZ (Ideal.Quotient.mk P_a s₁')) *
                  algebraMap (S ⧸ P_a) LZ (Ideal.Quotient.mk P_a s₂') := by rw [map_mul, mul_assoc]
            _ = algebraMap (S ⧸ P_a) LZ (Ideal.Quotient.mk P_a x₁ * Ideal.Quotient.mk P_a s₂') := by
                rw [hz₁, ← map_mul]
            _ = algebraMap (S ⧸ P_a) LZ (Ideal.Quotient.mk P_a x₂ * Ideal.Quotient.mk P_a s₁') := by rw [hEqQ]
            _ = (z₂ * algebraMap (S ⧸ P_a) LZ (Ideal.Quotient.mk P_a s₂')) *
                  algebraMap (S ⧸ P_a) LZ (Ideal.Quotient.mk P_a s₁') := by rw [map_mul, ← hz₂]
            _ = z₂ * algebraMap (S ⧸ P_a) LZ (Ideal.Quotient.mk P_a s₁' * Ideal.Quotient.mk P_a s₂') := by
                rw [map_mul]; ring
        · intro b'
          obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective b'
          obtain ⟨⟨x, ⟨t, ht⟩⟩, ha'⟩ := IsLocalization.surj q.asIdeal.primeCompl a'
          have htZ : Ideal.Quotient.mk P_a t ∈ qZ₀.asIdeal.primeCompl := by
            intro hmem
            rw [hqZ₀] at hmem
            have hcom : t ∈ (q.asIdeal.map (Ideal.Quotient.mk P_a)).comap (Ideal.Quotient.mk P_a) := hmem
            rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
              ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
              sup_eq_left.mpr hPa_le_q] at hcom
            exact ht hcom
          refine ⟨IsLocalization.mk' LZ (Ideal.Quotient.mk P_a x) ⟨_, htZ⟩, ?_⟩
          have hUt : IsUnit (πB (algebraMap S A t)) :=
            (IsLocalization.map_units A (⟨t, ht⟩ : q.asIdeal.primeCompl)).map πB
          apply hUt.mul_right_cancel
          have hspec : toB (IsLocalization.mk' LZ (Ideal.Quotient.mk P_a x) ⟨_, htZ⟩) *
              πB (algebraMap S A t) = πB (algebraMap S A x) := by
            have ht_eq : toB (algebraMap (S ⧸ P_a) LZ (Ideal.Quotient.mk P_a t)) = πB (algebraMap S A t) :=
              IsLocalization.lift_eq (M := qZ₀.asIdeal.primeCompl) _ (Ideal.Quotient.mk P_a t)
            have hx_eq : toB (algebraMap (S ⧸ P_a) LZ (Ideal.Quotient.mk P_a x)) = πB (algebraMap S A x) :=
              IsLocalization.lift_eq (M := qZ₀.asIdeal.primeCompl) _ (Ideal.Quotient.mk P_a x)
            rw [← ht_eq, ← map_mul, mul_comm,
              IsLocalization.mk'_spec' LZ (Ideal.Quotient.mk P_a x) ⟨_, htZ⟩, hx_eq]
          exact hspec.trans (by rw [← map_mul, ha'])
      let eB : LZ ≃+* B := RingEquiv.ofBijective toB htoB_bij
      have hImg := IsLocalRing.map_maximalIdeal_of_surjective eB.symm.toRingHom eB.symm.surjective
      rw [← hImg, hMaxB, Ideal.map_span, Set.image_singleton]
      congr 2; apply eB.injective
      change eB (eB.symm (πB bLoc)) = eB (algebraMap (S ⧸ P_a) LZ (Ideal.Quotient.mk P_a f₀S))
      rw [RingEquiv.apply_symm_apply]
      change πB bLoc = toB (algebraMap (S ⧸ P_a) LZ (Ideal.Quotient.mk P_a f₀S))
      rw [IsLocalization.lift_eq]
      change πB bLoc = πB (algebraMap S A f₀S)
      rw [hbLoc]
    haveI : IsLocalRing (CommRingCat.of (Localization.AtPrime qZ₀.asIdeal)) :=
      Localization.AtPrime.isLocalRing qZ₀.asIdeal
    have hMaxLocZ0 := hMaxLocZ (CommRingCat.of (Localization.AtPrime qZ₀.asIdeal))
    let genZ := (Spec.stalkIso (.of (S ⧸ P_a)) qZ₀).inv
      (algebraMap (S ⧸ P_a) (Localization.AtPrime qZ₀.asIdeal) (Ideal.Quotient.mk P_a f₀S))
    have hMaxStalkZ : IsLocalRing.maximalIdeal (XZ.presheaf.stalk qZ₀) = Ideal.span {genZ} := by
      have hImg := IsLocalRing.map_maximalIdeal_of_surjective (Spec.stalkIso (.of (S ⧸ P_a)) qZ₀).inv.hom
        (Spec.stalkIso (.of (S ⧸ P_a)) qZ₀).symm.commRingCatIsoToRingEquiv.surjective
      rw [← hImg, hMaxLocZ0, Ideal.map_span, Set.image_singleton]
    have hGermEqZ : XZ.germToFunctionField ⊤
          ((Scheme.ΓSpecIso (.of (S ⧸ P_a))).inv (Ideal.Quotient.mk P_a f₀S)) =
        algebraMap (XZ.presheaf.stalk qZ₀) XZ.functionField genZ := by
      haveI : Nonempty (⊤ : XZ.Opens) := ⟨⟨qZ₀, trivial⟩⟩
      rw [← Scheme.algebraMap_germ_eq_germToFunctionField (X := XZ) (U := ⊤) (x := qZ₀) (by trivial : qZ₀ ∈ (⊤ : XZ.Opens))]
      congr 1
      exact (congrArg (fun ψ => ψ (Ideal.Quotient.mk P_a f₀S))
        (Spec.algebraMap_stalkIso_inv (R := CommRingCat.of (S ⧸ P_a)) (x := qZ₀))).symm
    rw [hGermEqZ,
      TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk_eq_one hCohZ₀ (specializes_refl qZ₀)]
    simpa [TopCat.Presheaf.stalkSpecializes_refl] using hMaxStalkZ
  · intro qw hqw_le hCohQw hf1_qw
    have hDisj : Disjoint (q.asIdeal.primeCompl : Set S) (qw.asIdeal : Set S) :=
      Set.disjoint_left.mpr fun _ h1 h2 => h1 (hqw_le h2)
    let Pqw : PrimeSpectrum A := ⟨qw.asIdeal.map (algebraMap S A),
      IsLocalization.isPrime_of_isPrime_disjoint q.asIdeal.primeCompl A _ qw.isPrime hDisj⟩
    have hHtPqw : Order.height Pqw = 1 := by
      apply le_antisymm
      · refine Order.height_le fun c hcTop => ?_
        let cS : LTSeries (PrimeSpectrum S) :=
          { length := c.length
            toFun := fun k => ⟨(c k).asIdeal.comap (algebraMap S A), (c k).isPrime.comap _⟩
            step := fun k => by
              have hlt : (c k.castSucc).asIdeal < (c k.succ).asIdeal := c.step k
              show (c k.castSucc).asIdeal.comap (algebraMap S A) < (c k.succ).asIdeal.comap (algebraMap S A)
              refine lt_of_le_of_ne (Ideal.comap_mono hlt.le) fun heq => hlt.ne ?_
              have h1 := hMapComap (c k.castSucc).asIdeal
              have h2 := hMapComap (c k.succ).asIdeal
              rw [← h1, heq, h2] }
        have hcSTop : cS.last = ⟨qw.asIdeal, qw.isPrime⟩ := by
          apply PrimeSpectrum.ext
          change (c.last).asIdeal.comap (algebraMap S A) = qw.asIdeal
          rw [hcTop]
          exact IsLocalization.under_map_of_isPrime_disjoint q.asIdeal.primeCompl A qw.isPrime hDisj
        have hQwH : Order.height (⟨qw.asIdeal, qw.isPrime⟩ : PrimeSpectrum S) = 1 := by
          rw [← PrimeSpectrum.height_eq_orderHeight, idealHeight_eq_coheight (.of S) qw, hCohQw]
        exact (Order.length_le_height (p := cS) hcSTop.le).trans hQwH.le
      · have hbot_lt : (⊥ : PrimeSpectrum A) < Pqw :=
          lt_of_le_of_ne bot_le fun h => ha0 (by
            have hEq : (⊥ : Ideal A) = Pqw.asIdeal := congrArg PrimeSpectrum.asIdeal h
            have hmem : aLoc ∈ Pqw.asIdeal := haLoc ▸ Ideal.mem_map_of_mem _ hf1_qw
            exact Ideal.mem_bot.mp (hEq ▸ hmem))
        let c : LTSeries (PrimeSpectrum A) :=
          { length := 1, toFun := ![⊥, Pqw], step := fun k => by fin_cases k; exact hbot_lt }
        exact Order.length_le_height (p := c) (le_refl _)
    have hEqA : Pqw.asIdeal = Ideal.span {aLoc} := hUniq Pqw hHtPqw (haLoc ▸ Ideal.mem_map_of_mem _ hf1_qw)
    have h1 := IsLocalization.under_map_of_isPrime_disjoint q.asIdeal.primeCompl A qw.isPrime hDisj
    exact PrimeSpectrum.ext (by rw [← h1]; exact congrArg (Ideal.comap (algebraMap S A)) hEqA)

end HodgeAtoms.IncidenceChowClass

end
