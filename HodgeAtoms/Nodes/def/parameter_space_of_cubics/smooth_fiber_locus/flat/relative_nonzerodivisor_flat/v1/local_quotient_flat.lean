module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.local_quotient_flat.adic_injectivity
public import TauCeti.RingTheory.Flat.QuotientRegular
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian

public section

/-! The local algebra lemma used to pass fibrewise nonzerodivisors to a flat
principal quotient. -/

open scoped BigOperators

@[blueprint "def.parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.local_quotient_flat"]
theorem «def.parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.local_quotient_flat»
    {A B : Type*} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
      [CommRing B] [IsNoetherianRing B] [IsLocalRing B]
    (φ : A →+* B) [IsLocalHom φ]
    (hflat : letI := φ.toAlgebra; Module.Flat A B)
    (t : B)
    (ht : Function.Injective
      (fun x : B ⧸ Ideal.map φ (IsLocalRing.maximalIdeal A) =>
        Ideal.Quotient.mk (Ideal.map φ (IsLocalRing.maximalIdeal A)) t * x)) :
    letI := φ.toAlgebra
    Module.Flat A (B ⧸ Ideal.span {t}) ∧
      Function.Injective (fun x : B => t * x) := by
  let algebra : Algebra A B := φ.toAlgebra
  let : Module.Flat A B := hflat
  let m : Ideal A := IsLocalRing.maximalIdeal A
  let J : Ideal B := Ideal.map φ m
  have hJtop : J ≠ ⊤ := (IsLocalRing.map_maximalIdeal_lt_top φ).ne
  have hpow : ∀ n : ℕ, 1 ≤ n → Function.Injective
      (fun x : B ⧸ J ^ n => Ideal.Quotient.mk (J ^ n) t * x) := by
    intro n hn
    exact Ideal.Quotient.mul_injective_pow_map_maximalIdeal_of_flat φ hflat t ht n hn
  have hmem : ∀ n : ℕ, 1 ≤ n → ∀ x : B, t * x ∈ J ^ n → x ∈ J ^ n := by
    intro n hn x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply hpow n hn
    change Ideal.Quotient.mk (J ^ n) t * Ideal.Quotient.mk (J ^ n) x =
      Ideal.Quotient.mk (J ^ n) t * (0 : B ⧸ J ^ n)
    rw [mul_zero, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have htin : Function.Injective (fun x : B => t * x) := by
    intro x y hxy
    have hxi : x - y ∈ ⨅ n : ℕ, J ^ n := by
      rw [Submodule.mem_iInf]
      intro n
      cases n with
      | zero => simp
      | succ n =>
          apply hmem (n + 1) (by omega)
          have hzero : t * (x - y) = 0 := by
            change t * x = t * y at hxy
            rw [mul_sub, hxy, sub_self]
          rw [hzero]
          exact Ideal.zero_mem _
    have hzero : x - y = 0 := by
      rw [Ideal.iInf_pow_eq_bot_of_isLocalRing J hJtop] at hxi
      exact hxi
    exact sub_eq_zero.mp hzero
  have hideal : ∀ K : Ideal A, Function.Injective
      (fun x : B ⧸ Ideal.map φ K =>
        Ideal.Quotient.mk (Ideal.map φ K) t * x) := by
    intro K
    by_cases hK : K ≤ m
    · let L : Ideal B := Ideal.map (algebraMap A B) K
      let qA : A →+* A ⧸ K := Ideal.Quotient.mk K
      let qB : B →+* B ⧸ L := Ideal.Quotient.mk L
      have hKL : K ≤ L.comap φ := by
        intro a ha
        exact Ideal.mem_map_of_mem φ ha
      let ψ : A ⧸ K →+* B ⧸ L := Ideal.quotientMap L φ hKL
      have hψcomp : ψ.comp qA = qB.comp φ :=
        Ideal.quotientMap_comp_mk hKL
      have hKtop : K ≠ ⊤ := fun h => by
        rw [h] at hK
        exact (not_le_of_gt (IsLocalRing.maximalIdeal.isMaximal A).lt_top) hK
      let nontrivialQuotient : Nontrivial (A ⧸ K) :=
        Ideal.Quotient.nontrivial_iff.mpr hKtop
      let localQuotient : IsLocalRing (A ⧸ K) :=
        IsLocalRing.of_surjective' qA Ideal.Quotient.mk_surjective
      have hLJ : L ≤ J := Ideal.map_mono hK
      have hmax : IsLocalRing.maximalIdeal (A ⧸ K) = Ideal.map qA m :=
        (IsLocalRing.map_maximalIdeal_of_surjective qA Ideal.Quotient.mk_surjective).symm
      have hM0 : Ideal.map ψ (Ideal.map qA m) = Ideal.map qB J := by
        calc
          Ideal.map ψ (Ideal.map qA m) = Ideal.map (ψ.comp qA) m := m.map_map qA ψ
          _ = Ideal.map (qB.comp φ) m := congrArg (fun f => Ideal.map f m) hψcomp
          _ = Ideal.map qB (Ideal.map φ m) := (m.map_map φ qB).symm
          _ = Ideal.map qB J := rfl
      have hflatquot : letI := ψ.toAlgebra; Module.Flat (A ⧸ K) (B ⧸ L) := by
        let tensorAlgebra : Algebra (A ⧸ K) (TensorProduct A (A ⧸ K) B) :=
          Algebra.TensorProduct.leftAlgebra
        let e₀ := Algebra.TensorProduct.quotIdealMapEquivQuotTensor B K
        let eRing : (B ⧸ L) ≃+* TensorProduct A (A ⧸ K) B :=
          e₀.toRingEquiv
        let quotientAlgebra : Algebra (A ⧸ K) (B ⧸ L) := ψ.toAlgebra
        let e : (B ⧸ L) ≃ₗ[A ⧸ K] TensorProduct A (A ⧸ K) B :=
          { __ := eRing
            map_smul' := by
              intro a x
              obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
              obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
              have hsmul : Ideal.Quotient.mk K a • Ideal.Quotient.mk L b =
                  Ideal.Quotient.mk L (φ a * b) := by rfl
              rw [hsmul]
              simp [eRing, e₀, L]
              rw [TensorProduct.smul_tmul']
              have hbal := TensorProduct.smul_tmul (R := A) (R' := A)
                a (1 : A ⧸ K) b
              simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using hbal.symm }
        exact Module.Flat.of_linearEquiv e
      let M : Ideal (B ⧸ L) := Ideal.map ψ (IsLocalRing.maximalIdeal (A ⧸ K))
      have hM' : M = Ideal.map qB J := by
        dsimp [M]
        rw [hmax]
        exact hM0
      let r : B ⧸ L →+* B ⧸ J := Ideal.Quotient.factor hLJ
      have hLtop : L ≠ ⊤ := fun h => hJtop (top_unique (h ▸ hLJ))
      let nontrivialQuotientB : Nontrivial (B ⧸ L) :=
        Ideal.Quotient.nontrivial_iff.mpr hLtop
      let localQuotientB : IsLocalRing (B ⧸ L) :=
        IsLocalRing.of_surjective' qB Ideal.Quotient.mk_surjective
      have hrker : RingHom.ker r = Ideal.map qB J := by
        ext z
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
        constructor
        · intro hb
          exact Ideal.mem_map_of_mem qB (Ideal.Quotient.eq_zero_iff_mem.mp hb)
        · intro hb
          apply Ideal.Quotient.eq_zero_iff_mem.mpr
          have hb' : b ∈ J ⊔ L :=
            (Ideal.mem_quotient_iff_mem_sup).mp hb
          exact (sup_eq_left.mpr hLJ) ▸ hb'
      have hMker : M = RingHom.ker r := hM'.trans hrker.symm
      let e₁ : (B ⧸ L) ⧸ M ≃+* (B ⧸ L) ⧸ RingHom.ker r :=
        Ideal.quotEquivOfEq hMker
      let e₂ : (B ⧸ L) ⧸ RingHom.ker r ≃+* B ⧸ J :=
        RingHom.quotientKerEquivOfSurjective (f := r)
          (Ideal.Quotient.factor_surjective hLJ)
      let e : (B ⧸ L) ⧸ M ≃+* B ⧸ J := e₁.trans e₂
      have het : e (Ideal.Quotient.mk M (Ideal.Quotient.mk L t)) =
          Ideal.Quotient.mk J t := by
        calc
          e₂ (e₁ (Ideal.Quotient.mk M (Ideal.Quotient.mk L t))) =
              e₂ (Ideal.Quotient.mk (RingHom.ker r) (Ideal.Quotient.mk L t)) :=
            congrArg e₂ (Ideal.quotEquivOfEq_mk hMker (Ideal.Quotient.mk L t))
          _ = Ideal.Quotient.mk J t := by
            change r.kerLift (Ideal.Quotient.mk (RingHom.ker r)
              (Ideal.Quotient.mk L t)) = Ideal.Quotient.mk J t
            rw [RingHom.kerLift_mk]
            rfl
      have htquot : Function.Injective
          (fun x : (B ⧸ L) ⧸ M => Ideal.Quotient.mk M (Ideal.Quotient.mk L t) * x) := by
        intro x y hxy
        change Ideal.Quotient.mk M (Ideal.Quotient.mk L t) * x =
          Ideal.Quotient.mk M (Ideal.Quotient.mk L t) * y at hxy
        apply e.injective
        apply ht
        change e (Ideal.Quotient.mk M (Ideal.Quotient.mk L t)) * e x =
          e (Ideal.Quotient.mk M (Ideal.Quotient.mk L t)) * e y
        calc
          e (Ideal.Quotient.mk M (Ideal.Quotient.mk L t)) * e x =
              e (Ideal.Quotient.mk M (Ideal.Quotient.mk L t) * x) :=
            (map_mul e _ _).symm
          _ = e (Ideal.Quotient.mk M (Ideal.Quotient.mk L t) * y) := congrArg e hxy
          _ = e (Ideal.Quotient.mk M (Ideal.Quotient.mk L t)) * e y :=
            map_mul e _ _
      have hpowquot : ∀ n : ℕ, 1 ≤ n → Function.Injective
          (fun x : (B ⧸ L) ⧸ M ^ n =>
            Ideal.Quotient.mk (M ^ n) (Ideal.Quotient.mk L t) * x) := by
        intro n hn
        exact Ideal.Quotient.mul_injective_pow_map_maximalIdeal_of_flat ψ hflatquot
          (Ideal.Quotient.mk L t) htquot n hn
      have hMtop : M ≠ ⊤ := by
        rw [hM']
        intro htop
        have hc : L ⊔ J = ⊤ := by
          rw [← Ideal.comap_map_quotientMk L J, htop, Ideal.comap_top]
        have : J = ⊤ := (sup_eq_right.mpr hLJ) ▸ hc
        exact hJtop this
      have hmemquot : ∀ n : ℕ, 1 ≤ n → ∀ x : B ⧸ L,
          Ideal.Quotient.mk L t * x ∈ M ^ n → x ∈ M ^ n := by
        intro n hn x hx
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        apply hpowquot n hn
        change Ideal.Quotient.mk (M ^ n) (Ideal.Quotient.mk L t) *
            Ideal.Quotient.mk (M ^ n) x =
          Ideal.Quotient.mk (M ^ n) (Ideal.Quotient.mk L t) * (0 : (B ⧸ L) ⧸ M ^ n)
        rw [mul_zero, ← map_mul]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
      have htinquot : Function.Injective
          (fun x : B ⧸ L => Ideal.Quotient.mk L t * x) := by
        intro x y hxy
        have hxi : x - y ∈ ⨅ n : ℕ, M ^ n := by
          rw [Submodule.mem_iInf]
          intro n
          cases n with
          | zero => simp
          | succ n =>
              apply hmemquot (n + 1) (by omega)
              have hzero : Ideal.Quotient.mk L t * (x - y) = 0 := by
                change Ideal.Quotient.mk L t * x = Ideal.Quotient.mk L t * y at hxy
                rw [mul_sub, hxy, sub_self]
              rw [hzero]
              exact Ideal.zero_mem _
        have hzero : x - y = 0 := by
          rw [Ideal.iInf_pow_eq_bot_of_isLocalRing M hMtop] at hxi
          exact hxi
        exact sub_eq_zero.mp hzero
      intro x y hxy
      apply htinquot
      change Ideal.Quotient.mk L t * x = Ideal.Quotient.mk L t * y at hxy
      exact hxy
    · have hKtop : K = ⊤ := by
        have hex : ∃ a, a ∈ K ∧ a ∉ m := by
          by_contra h
          apply hK
          intro a ha
          by_contra ham
          exact h ⟨a, ha, ham⟩
        obtain ⟨a, haK, ham⟩ := hex
        exact Ideal.eq_top_of_isUnit_mem K haK
          (IsLocalRing.notMem_maximalIdeal.mp ham)
      rw [hKtop, Ideal.map_top]
      intro x y _
      exact Subsingleton.elim _ _
  refine ⟨?_, htin⟩
  refine Module.Flat.quotient_span_singleton_of_lTensor_mulLeft_injective t fun ⦃K⦄ _ => ?_
  let e := (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B K).toRingEquiv
  have hcomm : ∀ y : B ⧸ Ideal.map φ K,
      LinearMap.lTensor (A ⧸ K) (LinearMap.mulLeft A t) (e y) =
        e (Ideal.Quotient.mk (Ideal.map φ K) t * y) := by
    intro y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul]
    change LinearMap.lTensor (A ⧸ K) (LinearMap.mulLeft A t)
        (TensorProduct.tmul A (1 : A ⧸ K) b) =
      TensorProduct.tmul A (1 : A ⧸ K) (t * b)
    rw [LinearMap.lTensor_tmul, LinearMap.mulLeft_apply]
  intro z₁ z₂ h
  obtain ⟨y₁, rfl⟩ := e.surjective z₁
  obtain ⟨y₂, rfl⟩ := e.surjective z₂
  rw [hcomm, hcomm] at h
  exact congrArg e (hideal K (e.injective h))
