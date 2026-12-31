module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import TauCeti.RingTheory.Node.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Oka.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.MvPowerSeries.Ideal.Basic

@[expose] public section

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families

noncomputable section

open MvPolynomial AdicCompletion Ideal

/-- For a field `K` and a prime `P` of `K[u, v]/(uv)` containing `u` and `v`, the
maximal-ideal-adic completion of the localization at `P` is `K[[x, y]]/(xy)` as a `K`-algebra. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families.child4.model_completion"]
theorem nodeAlgebra_zero_localization_adicCompletion (K : Type*) [Field K]
    (P : Ideal (TauCeti.NodeAlgebra K 0)) [P.IsPrime]
    (hu : TauCeti.NodeAlgebra.coord (0 : K) 0 ∈ P) (hv : TauCeti.NodeAlgebra.coord (0 : K) 1 ∈ P) :
    Nonempty
      (AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime P)) (Localization.AtPrime P)
        ≃ₐ[K]
        (MvPowerSeries (Fin 2) K ⧸
          Ideal.span
            ({MvPowerSeries.X (σ := Fin 2) (R := K) 0 *
              MvPowerSeries.X (σ := Fin 2) (R := K) 1} :
              Set (MvPowerSeries (Fin 2) K)))) := by
  classical
  let A := TauCeti.NodeAlgebra K 0
  let u : A := TauCeti.NodeAlgebra.coord (0 : K) 0
  let v : A := TauCeti.NodeAlgebra.coord (0 : K) 1
  let m : Ideal A := Ideal.span {u, v}
  let mkA : MvPolynomial (Fin 2) K →ₐ[K] A := TauCeti.NodeAlgebra.mk (0 : K)
  let ev : A →ₐ[K] K := TauCeti.NodeAlgebra.lift (0 : K) 0 0 (by simp)
  have hfun : (![0, 0] : Fin 2 → K) = 0 := by
    ext i; fin_cases i <;> simp
  have hvars : MvPolynomial.idealOfVars (Fin 2) K =
      RingHom.ker (aeval (R := K) (0 : Fin 2 → K)).toRingHom := by
    ext p
    rw [RingHom.mem_ker]
    change p ∈ MvPolynomial.idealOfVars (Fin 2) K ↔ aeval (R := K) (0 : Fin 2 → K) p = 0
    rw [aeval_zero, Algebra.algebraMap_self, RingHom.id_apply,
      ← pow_one (MvPolynomial.idealOfVars (Fin 2) K), mem_pow_idealOfVars_iff']
    constructor
    · intro hp
      have hcoeff := hp 0 (by
        simp only [Finsupp.degree_apply, Finsupp.support_zero, Finset.sum_empty, Nat.zero_lt_one])
      simpa [constantCoeff_eq] using hcoeff
    · intro hp x hx
      have hx0 : Finsupp.degree x = 0 := Nat.lt_one_iff.mp hx
      have hx' : x = 0 := (Finsupp.degree_eq_zero_iff x).mp hx0
      simpa [hx', constantCoeff_eq] using hp
  have huX : u = mkA (X 0) := by
    dsimp [u, mkA]
    exact (TauCeti.NodeAlgebra.mk_X (0 : K) 0).symm
  have hvX : v = mkA (X 1) := by
    dsimp [v, mkA]
    exact (TauCeti.NodeAlgebra.mk_X (0 : K) 1).symm
  have hmap : m = (MvPolynomial.idealOfVars (Fin 2) K).map mkA.toRingHom := by
    apply le_antisymm
    · rw [Ideal.span_le]
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · rw [huX]
        exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨0, rfl⟩)
      · rw [hvX]
        exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨1, rfl⟩)
    · rw [Ideal.map_le_iff_le_comap, Ideal.span_le, Set.range_subset_iff]
      intro i
      rw [SetLike.mem_coe, Ideal.mem_comap]
      fin_cases i
      · change mkA (X 0) ∈ m
        rw [← huX]
        exact Ideal.subset_span (Set.mem_insert u {v})
      · change mkA (X 1) ∈ m
        rw [← hvX]
        exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton v))
  have hker : RingHom.ker (ev : A →+* K) = m := by
    ext x
    constructor
    · intro hx
      obtain ⟨p, rfl⟩ := TauCeti.NodeAlgebra.mk_surjective (0 : K) x
      have hp0 : aeval (0 : Fin 2 → K) p = 0 := by
        have hx' : ev (mkA p) = 0 := by simpa [mkA] using hx
        rw [TauCeti.NodeAlgebra.lift_mk, hfun] at hx'
        exact hx'
      have hp : p ∈ MvPolynomial.idealOfVars (Fin 2) K := by
        rw [hvars, RingHom.mem_ker]
        exact hp0
      rw [hmap]
      exact Ideal.mem_map_of_mem mkA.toRingHom hp
    · intro hx
      rw [hmap] at hx
      obtain ⟨p, hp, rfl⟩ :=
        (Ideal.mem_map_iff_of_surjective mkA.toRingHom
          (TauCeti.NodeAlgebra.mk_surjective (0 : K))).mp hx
      rw [RingHom.mem_ker]
      have hx' : ev (mkA p) = 0 := by
        rw [TauCeti.NodeAlgebra.lift_mk, hfun]
        rwa [hvars, RingHom.mem_ker] at hp
      simpa [mkA] using hx'
  have hsurj : Function.Surjective (ev : A → K) :=
    fun c ↦ ⟨algebraMap K A c, ev.commutes c⟩
  have hmMax : m.IsMaximal := by
    rw [← hker]
    exact RingHom.ker_isMaximal_of_surjective (ev : A →+* K) hsurj
  have hP : P = m := by
    have hle : m ≤ P := by
      rw [Ideal.span_le]
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact hu
      · exact hv
    exact (hmMax.eq_of_le (Ideal.IsPrime.ne_top inferInstance) hle).symm
  obtain rfl := hP
  have : m.IsMaximal := hmMax
  let S := Localization.AtPrime m
  have : IsLocalRing S := IsLocalization.AtPrime.isLocalRing (S := S) m
  let eN (n : ℕ) : (A ⧸ m ^ n) ≃ₐ[A] S ⧸ IsLocalRing.maximalIdeal S ^ n :=
    IsLocalization.AtPrime.equivQuotMaximalIdealPow m S n
  let fS (n : ℕ) : AdicCompletion (IsLocalRing.maximalIdeal S) S →+* A ⧸ m ^ n :=
    (eN n).symm.toRingHom.comp
      (AdicCompletion.evalₐ (IsLocalRing.maximalIdeal S) n).toRingHom
  have hfS : ∀ {i j : ℕ} (hij : i ≤ j),
      (Ideal.Quotient.factorPow m hij).comp (fS j) = fS i := by
    intro i j hij
    ext x
    apply (eN i).injective
    obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective
      ((eN j).symm (AdicCompletion.evalₐ (IsLocalRing.maximalIdeal S) j x))
    have hj : AdicCompletion.evalₐ (IsLocalRing.maximalIdeal S) j x =
        Ideal.Quotient.mk _ (algebraMap A S q) := by
      rw [← IsLocalization.AtPrime.equivQuotMaximalIdealPow_apply_mk m S j q, hq]
      exact ((eN j).apply_symm_apply _).symm
    have hi : AdicCompletion.evalₐ (IsLocalRing.maximalIdeal S) i x =
        Ideal.Quotient.mk _ (algebraMap A S q) := by
      rw [← AdicCompletion.factorPow_evalₐ (IsLocalRing.maximalIdeal S) hij x, hj]
      rfl
    have hgoal : (eN i) (Ideal.Quotient.factorPow m hij
        ((eN j).symm (AdicCompletion.evalₐ (IsLocalRing.maximalIdeal S) j x))) =
        (eN i) ((eN i).symm (AdicCompletion.evalₐ (IsLocalRing.maximalIdeal S) i x)) := by
      rw [← hq, Ideal.Quotient.factor_mk,
        IsLocalization.AtPrime.equivQuotMaximalIdealPow_apply_mk,
        AlgEquiv.apply_symm_apply, hi]
    simpa [fS] using hgoal
  let fA (n : ℕ) : AdicCompletion m A →+* S ⧸ IsLocalRing.maximalIdeal S ^ n :=
    (eN n).toRingHom.comp (AdicCompletion.evalₐ m n).toRingHom
  have hfA : ∀ {i j : ℕ} (hij : i ≤ j),
      (Ideal.Quotient.factorPow (IsLocalRing.maximalIdeal S) hij).comp (fA j) = fA i := by
    intro i j hij
    ext x
    obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ m j x)
    have hi : AdicCompletion.evalₐ m i x = Ideal.Quotient.mk (m ^ i) q := by
      rw [← AdicCompletion.factorPow_evalₐ m hij x, ← hq]
      exact Ideal.Quotient.factor_mk _ q
    simp only [fA, RingHom.comp_apply]
    change Ideal.Quotient.factorPow (IsLocalRing.maximalIdeal S) hij
        ((eN j) (AdicCompletion.evalₐ m j x)) = (eN i) (AdicCompletion.evalₐ m i x)
    rw [← hq, hi]
    rfl
  let toAhom : AdicCompletion (IsLocalRing.maximalIdeal S) S →+* AdicCompletion m A :=
    AdicCompletion.liftRingHom m fS hfS
  let toLochom : AdicCompletion m A →+* AdicCompletion (IsLocalRing.maximalIdeal S) S :=
    AdicCompletion.liftRingHom (IsLocalRing.maximalIdeal S) fA hfA
  have hAS : toLochom.comp toAhom = RingHom.id _ := by
    refine RingHom.ext fun x => ?_
    refine AdicCompletion.ext_evalₐ fun n => ?_
    simp only [RingHom.comp_apply, RingHom.id_apply]
    dsimp only [toLochom]
    rw [AdicCompletion.evalₐ_liftRingHom]
    simp only [fA, RingHom.comp_apply]
    change (eN n) (AdicCompletion.evalₐ m n (AdicCompletion.liftRingHom m fS hfS x)) =
      AdicCompletion.evalₐ (IsLocalRing.maximalIdeal S) n x
    rw [AdicCompletion.evalₐ_liftRingHom]
    simp only [fS, RingHom.comp_apply]
    change (eN n) ((eN n).symm (AdicCompletion.evalₐ (IsLocalRing.maximalIdeal S) n x)) = _
    rw [AlgEquiv.apply_symm_apply]
  have hSA : toAhom.comp toLochom = RingHom.id _ := by
    refine RingHom.ext fun x => ?_
    refine AdicCompletion.ext_evalₐ fun n => ?_
    simp only [RingHom.comp_apply, RingHom.id_apply]
    dsimp only [toAhom]
    rw [AdicCompletion.evalₐ_liftRingHom]
    simp only [fS, RingHom.comp_apply]
    change (eN n).symm (AdicCompletion.evalₐ (IsLocalRing.maximalIdeal S) n
        (AdicCompletion.liftRingHom (IsLocalRing.maximalIdeal S) fA hfA x)) =
      AdicCompletion.evalₐ m n x
    rw [AdicCompletion.evalₐ_liftRingHom]
    simp only [fA, RingHom.comp_apply]
    change (eN n).symm ((eN n) (AdicCompletion.evalₐ m n x)) = _
    rw [AlgEquiv.symm_apply_apply]
  let eRing : AdicCompletion (IsLocalRing.maximalIdeal S) S ≃+* AdicCompletion m A :=
    RingEquiv.ofRingHom toAhom toLochom hSA hAS
  have hcomm : ∀ k : K, eRing (algebraMap K _ k) = algebraMap K _ k := by
    intro k
    refine AdicCompletion.ext_evalₐ fun n => ?_
    rw [show (eRing : _ → _) (algebraMap K _ k) = toAhom (algebraMap K _ k) from rfl]
    dsimp only [toAhom]
    rw [AdicCompletion.evalₐ_liftRingHom, AdicCompletion.algebraMap_apply,
      AdicCompletion.algebraMap_apply]
    simp only [fS, RingHom.comp_apply]
    change (eN n).symm (AdicCompletion.evalₐ (IsLocalRing.maximalIdeal S) n
        (AdicCompletion.of (IsLocalRing.maximalIdeal S) S (algebraMap K S k))) =
      Ideal.Quotient.mk _ (algebraMap K A k)
    apply (eN n).injective
    rw [AlgEquiv.apply_symm_apply, AdicCompletion.evalₐ_of,
      IsLocalization.AtPrime.equivQuotMaximalIdealPow_apply_mk,
      IsScalarTower.algebraMap_apply K A S]
  have hloc : Nonempty
      (AdicCompletion (IsLocalRing.maximalIdeal S) S ≃ₐ[K] AdicCompletion m A) :=
    ⟨AlgEquiv.ofRingEquiv (e := eRing) hcomm⟩
  have hseries : Nonempty
      (AdicCompletion m A ≃ₐ[K]
        (MvPowerSeries (Fin 2) K ⧸
          Ideal.span
            ({MvPowerSeries.X (σ := Fin 2) (R := K) 0 *
              MvPowerSeries.X (σ := Fin 2) (R := K) 1} :
              Set (MvPowerSeries (Fin 2) K)))) := by
    let pxy : MvPolynomial (Fin 2) K := X 0 * X 1 - C 0
    let sxy : MvPowerSeries (Fin 2) K :=
      MvPowerSeries.X 0 * MvPowerSeries.X 1
    let Iv : Ideal (MvPolynomial (Fin 2) K) := MvPolynomial.idealOfVars (Fin 2) K
    let coeAlg : MvPolynomial (Fin 2) K →ₐ[K] MvPowerSeries (Fin 2) K :=
      MvPolynomial.coeToMvPowerSeries.algHom K
    let T := MvPowerSeries (Fin 2) K ⧸ Ideal.span {sxy}
    let mPow : Ideal (MvPowerSeries (Fin 2) K) := Ideal.span (Set.range MvPowerSeries.X)
    let J : Ideal T := mPow.map (Ideal.Quotient.mkₐ K (Ideal.span {sxy}))
    let polySup (n : ℕ) : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {pxy} ⊔ Iv ^ n
    let powSup (n : ℕ) : Ideal (MvPowerSeries (Fin 2) K) := Ideal.span {sxy} ⊔ mPow ^ n
    have hcoe_pxy : coeAlg pxy = sxy := by
      have hp : pxy = X 0 * X 1 := by simp [pxy]
      rw [hp]
      simp [coeAlg, MvPolynomial.coeToMvPowerSeries.algHom_apply, Algebra.algebraMap_self,
        MvPowerSeries.map_id, RingHom.id_apply, MvPolynomial.coe_mul, MvPolynomial.coe_X, sxy]
    have pure_iff {φ : MvPowerSeries (Fin 2) K} :
        φ ∈ Ideal.span {sxy} ↔
          ∀ d : Fin 2 →₀ ℕ, d 0 = 0 ∨ d 1 = 0 → MvPowerSeries.coeff d φ = 0 := by
      rw [Ideal.mem_span_singleton]
      constructor
      · rintro ⟨ψ, rfl⟩ d hd
        have hX : MvPowerSeries.X (0 : Fin 2) ∣ sxy * ψ :=
          dvd_mul_of_dvd_left (dvd_mul_right _ _) _
        have hY : MvPowerSeries.X (1 : Fin 2) ∣ sxy * ψ :=
          dvd_mul_of_dvd_left (dvd_mul_left _ _) _
        rcases hd with hd | hd
        · exact (MvPowerSeries.X_dvd_iff.mp hX) d hd
        · exact (MvPowerSeries.X_dvd_iff.mp hY) d hd
      · intro h
        have hX : MvPowerSeries.X (0 : Fin 2) ∣ φ :=
          MvPowerSeries.X_dvd_iff.mpr fun d hd => h d (Or.inl hd)
        have hY : MvPowerSeries.X (1 : Fin 2) ∣ φ :=
          MvPowerSeries.X_dvd_iff.mpr fun d hd => h d (Or.inr hd)
        obtain ⟨g, hg⟩ := hX
        have hYg : MvPowerSeries.X 1 ∣ g := by
          rw [MvPowerSeries.X_dvd_iff]
          intro t ht
          have hcoeff : MvPowerSeries.coeff t g =
              MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 1 + t) φ := by
            rw [hg, MvPowerSeries.X, ← one_mul (MvPowerSeries.coeff t g)]
            exact (MvPowerSeries.coeff_add_monomial_mul
              (Finsupp.single (0 : Fin 2) 1) t g (1 : K)).symm
          rw [hcoeff]
          apply (MvPowerSeries.X_dvd_iff.mp hY)
          simp [Finsupp.add_apply, ht]
        obtain ⟨ψ, rfl⟩ := hYg
        refine ⟨ψ, ?_⟩
        rw [hg, mul_assoc]
    have mem_powSup {n : ℕ} {φ : MvPowerSeries (Fin 2) K} :
        φ ∈ powSup n ↔
          ∀ d : Fin 2 →₀ ℕ, Finsupp.degree d < n → d 0 = 0 ∨ d 1 = 0 →
            MvPowerSeries.coeff d φ = 0 := by
      constructor
      · intro hφ d hd hp
        rw [← Ideal.mem_quotient_iff_mem_sup (I := mPow ^ n) (J := Ideal.span {sxy})] at hφ
        obtain ⟨x, hx, hxe⟩ :=
          (Ideal.mem_map_iff_of_surjective (Ideal.Quotient.mk (mPow ^ n))
            Ideal.Quotient.mk_surjective).1 hφ
        rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem] at hxe
        have hx0 : MvPowerSeries.coeff d x = 0 := (pure_iff.mp hx) d hp
        have hsub : MvPowerSeries.coeff d (x - φ) = 0 := by
          rw [MvPowerSeries.mem_pow_span_range_X_iff_le_order] at hxe
          exact MvPowerSeries.coeff_of_lt_order ((Nat.cast_lt.mpr hd).trans_le hxe)
        rw [map_sub, sub_eq_zero] at hsub
        rw [← hsub]
        exact hx0
      · intro hφ
        let mixed : MvPowerSeries (Fin 2) K :=
          fun d => if d 0 = 0 ∨ d 1 = 0 then 0 else φ d
        let rest : MvPowerSeries (Fin 2) K :=
          fun d => if d 0 = 0 ∨ d 1 = 0 then φ d else 0
        have hsum : φ = mixed + rest := by
          ext d
          rw [map_add, MvPowerSeries.coeff_apply, MvPowerSeries.coeff_apply,
            MvPowerSeries.coeff_apply]
          by_cases hp : d 0 = 0 ∨ d 1 = 0
          · simp [mixed, rest, hp]
          · simp [mixed, rest, hp]
        have hmixed : mixed ∈ Ideal.span {sxy} := pure_iff.mpr fun d hd => by
          rw [MvPowerSeries.coeff_apply]
          simp [mixed, hd]
        have hrest : rest ∈ mPow ^ n := by
          rw [MvPowerSeries.mem_pow_span_range_X_iff_le_order]
          refine MvPowerSeries.nat_le_order fun d hd => ?_
          rw [MvPowerSeries.coeff_apply]
          by_cases hp : d 0 = 0 ∨ d 1 = 0
          · simp only [rest, hp]
            simpa [MvPowerSeries.coeff_apply] using hφ d hd hp
          · simp [rest, hp]
        exact hsum.symm ▸ Submodule.add_mem_sup hmixed hrest
    have hJn (n : ℕ) :
        J ^ n = (mPow ^ n).map (Ideal.Quotient.mkₐ K (Ideal.span {sxy})) := by
      simp [J, Ideal.map_pow]
    have htop (n : ℕ) : (J ^ n • (⊤ : Ideal T)) = J ^ n := by simp
    have memJ {n : ℕ} {x : MvPowerSeries (Fin 2) K} :
        Ideal.Quotient.mk (Ideal.span {sxy}) x ∈ J ^ n ↔ x ∈ powSup n := by
      rw [hJn n]
      set_option backward.isDefEq.respectTransparency false in
      have hmap :
          (mPow ^ n).map (Ideal.Quotient.mkₐ K (Ideal.span {sxy})) =
            (mPow ^ n).map (Ideal.Quotient.mk (Ideal.span {sxy})) := rfl
      rw [hmap, Ideal.mem_quotient_iff_mem_sup, sup_comm]
    have hmn (n : ℕ) : m ^ n = (Iv ^ n).map mkA.toRingHom := by
      rw [hmap, Ideal.map_pow]
    have htrunc_mem (n : ℕ) : MvPowerSeries.truncTotal n sxy ∈ polySup n := by
      classical
      let e2 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
      have hs : sxy = MvPowerSeries.monomial e2 (1 : K) := by
        simp [sxy, e2, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, mul_one]
      have hdeg : Finsupp.degree e2 = 2 := by
        simp [e2, map_add, Finsupp.degree_single]
      have hq : MvPowerSeries.truncTotal n sxy =
          if Finsupp.degree e2 < n then MvPolynomial.monomial e2 (1 : K) else 0 := by
        ext d
        rw [MvPowerSeries.coeff_truncTotal_eq_ite]
        by_cases hn : Finsupp.degree e2 < n <;> by_cases hd : Finsupp.degree d < n <;>
          by_cases hde : d = e2
        · subst hde
          simp [hn, hs, MvPolynomial.coeff_monomial]
        · simp [hn, hd, hs, hde, ne_comm, MvPowerSeries.coeff_monomial,
            MvPolynomial.coeff_monomial]
        · exact absurd (hde ▸ hn) hd
        · simp [hn, hd, hde, ne_comm, MvPolynomial.coeff_monomial]
        · exact absurd (hde ▸ hd) hn
        · simp [hn, hd, hs, hde, MvPowerSeries.coeff_monomial]
        · subst hde
          simp [hn]
        · simp [hn, hd]
      split_ifs at hq with hn
      · rw [hq]
        refine Submodule.mem_sup_left ?_
        rw [Ideal.mem_span_singleton]
        refine ⟨1, ?_⟩
        have hmon : MvPolynomial.monomial e2 (1 : K) = X 0 * X 1 := by
          simp [e2, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
        simp [hmon, pxy]
      · simp [hq]
    let toPoly (n : ℕ) : MvPowerSeries (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K ⧸ polySup n :=
      (Ideal.Quotient.factorₐ K (le_sup_right : Iv ^ n ≤ polySup n)).comp
        ((MvPowerSeries.truncTotalAlgHom (Fin 2) K n).restrictScalars K)
    let toPow (n : ℕ) : MvPolynomial (Fin 2) K →ₐ[K] MvPowerSeries (Fin 2) K ⧸ powSup n :=
      (Ideal.Quotient.mkₐ K (powSup n)).comp coeAlg
    have hkillPow (n : ℕ) (a : MvPowerSeries (Fin 2) K) (ha : a ∈ powSup n) :
        toPoly n a = 0 := by
      have hker : powSup n ≤ RingHom.ker (toPoly n).toRingHom := by
        rw [sup_le_iff]
        constructor
        · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
          change toPoly n sxy = 0
          dsimp only [toPoly]
          rw [AlgHom.comp_apply]
          rw [show (MvPowerSeries.truncTotalAlgHom (Fin 2) K n).restrictScalars K sxy =
              (MvPowerSeries.truncTotal n sxy : MvPolynomial (Fin 2) K ⧸ Iv ^ n) from rfl]
          rw [Ideal.Quotient.factorₐ_apply_mk, Ideal.Quotient.eq_zero_iff_mem]
          exact htrunc_mem n
        · intro f hf
          rw [RingHom.mem_ker]
          change toPoly n f = 0
          have htr0 : MvPowerSeries.truncTotal n f = 0 := by
            ext d
            rw [MvPowerSeries.coeff_truncTotal_eq_ite]
            split_ifs with hd
            · rw [MvPowerSeries.mem_pow_span_range_X_iff_le_order] at hf
              exact MvPowerSeries.coeff_of_lt_order ((Nat.cast_lt.mpr hd).trans_le hf)
            · rfl
          dsimp only [toPoly]
          rw [AlgHom.comp_apply]
          rw [show (MvPowerSeries.truncTotalAlgHom (Fin 2) K n).restrictScalars K f =
              Ideal.Quotient.mk (Iv ^ n) (MvPowerSeries.truncTotal n f) from rfl]
          rw [htr0, _root_.map_zero, _root_.map_zero]
      exact (RingHom.mem_ker (f := (toPoly n).toRingHom)).1 (hker ha)
    have hkillPoly (n : ℕ) (a : MvPolynomial (Fin 2) K) (ha : a ∈ polySup n) :
        toPow n a = 0 := by
      have hker : polySup n ≤ RingHom.ker (toPow n).toRingHom := by
        rw [sup_le_iff]
        constructor
        · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
          change toPow n pxy = 0
          dsimp only [toPow]
          rw [AlgHom.comp_apply, hcoe_pxy, Ideal.Quotient.mkₐ_eq_mk,
            Ideal.Quotient.eq_zero_iff_mem]
          exact Submodule.mem_sup_left (Ideal.mem_span_singleton_self sxy)
        · intro v hv
          rw [RingHom.mem_ker]
          change toPow n v = 0
          dsimp only [toPow]
          rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
            Ideal.Quotient.eq_zero_iff_mem]
          refine Submodule.mem_sup_right ?_
          rw [MvPowerSeries.mem_pow_span_range_X_iff_le_order]
          refine MvPowerSeries.nat_le_order fun d hd => ?_
          have hv0 : v.coeff d = 0 :=
            (MvPolynomial.mem_pow_idealOfVars_iff' n v).mp hv d hd
          simp [coeAlg, MvPolynomial.coeToMvPowerSeries.algHom_apply, Algebra.algebraMap_self,
            MvPowerSeries.map_id, RingHom.id_apply, MvPolynomial.coeff_coe, hv0]
      exact (RingHom.mem_ker (f := (toPow n).toRingHom)).1 (hker ha)
    let fromPow (n : ℕ) : MvPowerSeries (Fin 2) K ⧸ powSup n →ₐ[K]
        MvPolynomial (Fin 2) K ⧸ polySup n :=
      Ideal.Quotient.liftₐ (powSup n) (toPoly n) (hkillPow n)
    let fromPoly (n : ℕ) : MvPolynomial (Fin 2) K ⧸ polySup n →ₐ[K]
        MvPowerSeries (Fin 2) K ⧸ powSup n :=
      Ideal.Quotient.liftₐ (polySup n) (toPow n) (hkillPoly n)
    have hcompPow (n : ℕ) :
        (fromPoly n).comp (fromPow n) = AlgHom.id K (MvPowerSeries (Fin 2) K ⧸ powSup n) := by
      ext z
      obtain ⟨φ, rfl⟩ := Ideal.Quotient.mk_surjective z
      have h1 : fromPow n (Ideal.Quotient.mk (powSup n) φ) = toPoly n φ :=
        AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp (powSup n) (toPoly n) (hkillPow n)) φ
      have htrunc_mk : toPoly n φ =
          Ideal.Quotient.mk (polySup n) (MvPowerSeries.truncTotal n φ) := by
        have htr : (MvPowerSeries.truncTotalAlgHom (Fin 2) K n) φ =
            (MvPowerSeries.truncTotal n φ : MvPolynomial (Fin 2) K ⧸ Iv ^ n) := rfl
        simp [toPoly, htr, polySup]
      have h2 : fromPoly n (Ideal.Quotient.mk (polySup n) (MvPowerSeries.truncTotal n φ)) =
          toPow n (MvPowerSeries.truncTotal n φ) :=
        AlgHom.congr_fun
          (Ideal.Quotient.liftₐ_comp (polySup n) (toPow n) (hkillPoly n)) _
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      rw [h1, htrunc_mk, h2]
      simp only [toPow, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
      rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem]
      refine Submodule.mem_sup_right ?_
      rw [MvPowerSeries.mem_pow_span_range_X_iff_le_order]
      refine MvPowerSeries.nat_le_order fun d hd => ?_
      rw [map_sub, sub_eq_zero]
      simp only [coeAlg, MvPolynomial.coeToMvPowerSeries.algHom_apply, Algebra.algebraMap_self,
        MvPowerSeries.map_id, RingHom.id_apply, MvPolynomial.coeff_coe,
        MvPowerSeries.coeff_truncTotal φ hd]
    have hcompPoly (n : ℕ) :
        (fromPow n).comp (fromPoly n) = AlgHom.id K (MvPolynomial (Fin 2) K ⧸ polySup n) := by
      ext z
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
      have h1 : fromPoly n (Ideal.Quotient.mk (polySup n) p) = toPow n p :=
        AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp (polySup n) (toPow n) (hkillPoly n)) p
      simp only [AlgHom.comp_apply]
      rw [h1]
      simp only [toPow, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
      have h2 : fromPow n (Ideal.Quotient.mk (powSup n) (coeAlg p)) = toPoly n (coeAlg p) :=
        AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp (powSup n) (toPoly n) (hkillPow n)) _
      simp only [AlgHom.id_apply]
      rw [h2]
      have hcomm : (MvPowerSeries.truncTotalAlgHom (Fin 2) K n) (coeAlg p) =
          Ideal.Quotient.mk (Iv ^ n) p :=
        (MvPowerSeries.truncTotalAlgHom (Fin 2) K n).commutes p
      simp only [toPoly, AlgHom.comp_apply, AlgHom.coe_restrictScalars']
      rw [hcomm, Ideal.Quotient.factorₐ_apply_mk]
    let ePhi (n : ℕ) : (MvPolynomial (Fin 2) K ⧸ polySup n) ≃ₐ[K]
        (MvPowerSeries (Fin 2) K ⧸ powSup n) :=
      AlgEquiv.ofAlgHom (fromPoly n) (fromPow n) (hcompPow n) (hcompPoly n)
    have hspan : Ideal.span {pxy} = RingHom.ker mkA := by
      exact (TauCeti.NodeAlgebra.ker_mk (0 : K)).symm
    let eNode : (MvPolynomial (Fin 2) K ⧸ Ideal.span {pxy}) ≃ₐ[K] A :=
      (Ideal.quotientEquivAlgOfEq K hspan).trans
        (Ideal.quotientKerAlgEquivOfSurjective (f := mkA)
          (TauCeti.NodeAlgebra.mk_surjective (0 : K)))
    have hnode (p : MvPolynomial (Fin 2) K) :
        eNode (Ideal.Quotient.mk (Ideal.span {pxy}) p) = mkA p := by
      dsimp only [eNode]
      rw [AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
        Ideal.quotientKerAlgEquivOfSurjective_mk]
    have htransport (n : ℕ) :
        m ^ n =
          ((Iv ^ n).map (Ideal.Quotient.mkₐ K (Ideal.span {pxy}))).map
            (eNode : (MvPolynomial (Fin 2) K ⧸ Ideal.span {pxy}) →+* A) := by
      have hc :
          (eNode : (MvPolynomial (Fin 2) K ⧸ Ideal.span {pxy}) →+* A).comp
              (Ideal.Quotient.mkₐ K (Ideal.span {pxy})).toRingHom =
            mkA.toRingHom := by
        refine RingHom.ext fun p => ?_
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Ideal.Quotient.mkₐ_eq_mk]
        exact hnode p
      have hmap_eq :
          (Iv ^ n).map (Ideal.Quotient.mkₐ K (Ideal.span {pxy})) =
            (Iv ^ n).map (Ideal.Quotient.mkₐ K (Ideal.span {pxy})).toRingHom := rfl
      rw [hmap_eq]
      calc
        m ^ n = (Iv ^ n).map mkA.toRingHom := hmn n
        _ = (Iv ^ n).map ((eNode : (MvPolynomial (Fin 2) K ⧸ Ideal.span {pxy}) →+* A).comp
            (Ideal.Quotient.mkₐ K (Ideal.span {pxy})).toRingHom) := by
            rw [← hc]
        _ = ((Iv ^ n).map (Ideal.Quotient.mkₐ K (Ideal.span {pxy})).toRingHom).map
            (eNode : (MvPolynomial (Fin 2) K ⧸ Ideal.span {pxy}) →+* A) :=
          (Ideal.map_map (Ideal.Quotient.mkₐ K (Ideal.span {pxy})).toRingHom
            (eNode : (MvPolynomial (Fin 2) K ⧸ Ideal.span {pxy}) →+* A)).symm
    let eA (n : ℕ) : (A ⧸ m ^ n) ≃ₐ[K] MvPolynomial (Fin 2) K ⧸ polySup n :=
      (Ideal.quotientEquivAlg ((Iv ^ n).map (Ideal.Quotient.mkₐ K (Ideal.span {pxy}))) (m ^ n)
          eNode (htransport n)).symm.trans
        (DoubleQuot.quotQuotEquivQuotSupₐ K (Ideal.span {pxy}) (Iv ^ n))
    let eT (n : ℕ) : (T ⧸ J ^ n) ≃ₐ[K] MvPowerSeries (Fin 2) K ⧸ powSup n :=
      (Ideal.quotientEquivAlgOfEq K (hJn n)).trans
        (DoubleQuot.quotQuotEquivQuotSupₐ K (Ideal.span {sxy}) (mPow ^ n))
    let e (n : ℕ) : (A ⧸ m ^ n) ≃ₐ[K] (T ⧸ J ^ n) :=
      (eA n).trans ((ePhi n).trans (eT n).symm)
    have e_apply (n : ℕ) (p : MvPolynomial (Fin 2) K) :
        e n (Ideal.Quotient.mk (m ^ n) (mkA p)) =
          Ideal.Quotient.mk (J ^ n)
            (Ideal.Quotient.mk (Ideal.span {sxy}) (coeAlg p)) := by
      change (eT n).symm (ePhi n (eA n (Ideal.Quotient.mk (m ^ n) (mkA p)))) = _
      have hA : eA n (Ideal.Quotient.mk (m ^ n) (mkA p)) =
          Ideal.Quotient.mk (polySup n) p := by
        set_option backward.isDefEq.respectTransparency false in
        dsimp only [eA, polySup]
        rw [AlgEquiv.trans_apply, DoubleQuot.coe_quotQuotEquivQuotSupₐ,
          ← DoubleQuot.quotQuotEquivQuotSup_quotQuotMk]
        apply congrArg
        rw [AlgEquiv.symm_apply_eq, DoubleQuot.quotQuotMk, RingHom.comp_apply]
        set_option backward.isDefEq.respectTransparency false in
        rw [show Ideal.Quotient.mk (Ideal.map (Ideal.Quotient.mk (Ideal.span {pxy})) (Iv ^ n))
              (Ideal.Quotient.mk (Ideal.span {pxy}) p) =
            Ideal.Quotient.mk (Ideal.map (Ideal.Quotient.mkₐ K (Ideal.span {pxy})) (Iv ^ n))
              (Ideal.Quotient.mk (Ideal.span {pxy}) p) from rfl,
          Ideal.quotientEquivAlg_mk, hnode]
      rw [hA]
      have hPhi : ePhi n (Ideal.Quotient.mk (polySup n) p) =
          Ideal.Quotient.mk (powSup n) (coeAlg p) := by
        simp only [ePhi, AlgEquiv.ofAlgHom_apply]
        exact AlgHom.congr_fun
          (Ideal.Quotient.liftₐ_comp (polySup n) (toPow n) (hkillPoly n)) p
      rw [hPhi, AlgEquiv.symm_apply_eq]
      set_option backward.isDefEq.respectTransparency false in
      dsimp only [eT, powSup]
      rw [AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
        DoubleQuot.coe_quotQuotEquivQuotSupₐ]
      rw [show Ideal.Quotient.mk
            ((mPow ^ n).map (Ideal.Quotient.mkₐ K (Ideal.span {sxy})))
            (Ideal.Quotient.mk (Ideal.span {sxy}) (coeAlg p)) =
          DoubleQuot.quotQuotMk (Ideal.span {sxy}) (mPow ^ n) (coeAlg p) from rfl]
      exact DoubleQuot.quotQuotEquivQuotSup_quotQuotMk _ _ _
    have he {a b : ℕ} (hab : a ≤ b) :
        (Ideal.Quotient.factorₐ K (Ideal.pow_le_pow_right hab)).comp (e b).toAlgHom =
          (e a).toAlgHom.comp
            (Ideal.Quotient.factorₐ K (Ideal.pow_le_pow_right hab)) := by
      ext z
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨p, rfl⟩ := TauCeti.NodeAlgebra.mk_surjective (0 : K) t
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
      rw [e_apply, Ideal.Quotient.factorₐ_apply_mk, Ideal.Quotient.factorₐ_apply_mk, e_apply]
    have hhaus : IsHausdorff J T := by
      refine ⟨fun x hx => ?_⟩
      obtain ⟨φ, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hmem : ∀ n, φ ∈ powSup n := by
        intro n
        have hx' := SModEq.zero.mp (hx n)
        rw [htop n] at hx'
        exact memJ.mp hx'
      have hpure : ∀ d : Fin 2 →₀ ℕ, d 0 = 0 ∨ d 1 = 0 → MvPowerSeries.coeff d φ = 0 := by
        intro d hd
        exact (mem_powSup.mp (hmem (Finsupp.degree d + 1))) d (Nat.lt_succ_self _) hd
      rw [Ideal.Quotient.eq_zero_iff_mem, pure_iff]
      exact hpure
    have hprec : IsPrecomplete J T := by
      refine ⟨fun f hf => ?_⟩
      choose g hg using fun n => Ideal.Quotient.mk_surjective (f n)
      let L : MvPowerSeries (Fin 2) K := fun d =>
        if d 0 = 0 ∨ d 1 = 0 then
          MvPowerSeries.coeff d (g (Finsupp.degree d + 1))
        else 0
      refine ⟨Ideal.Quotient.mk (Ideal.span {sxy}) L, fun n => ?_⟩
      rw [SModEq.sub_mem, htop n, ← hg n, ← map_sub, memJ]
      refine mem_powSup.mpr fun d hd hp => ?_
      have hagree : MvPowerSeries.coeff d (g (Finsupp.degree d + 1)) =
          MvPowerSeries.coeff d (g n) := by
        have hkn : Finsupp.degree d + 1 ≤ n := Nat.succ_le_of_lt hd
        have hsm := hf hkn
        rw [SModEq.sub_mem, htop _] at hsm
        have hsub : g (Finsupp.degree d + 1) - g n ∈ powSup (Finsupp.degree d + 1) := by
          rw [← memJ, map_sub, hg, hg]
          exact hsm
        have hzero := (mem_powSup.mp hsub) d (Nat.lt_succ_self _) hp
        rw [map_sub, sub_eq_zero] at hzero
        exact hzero
      rw [map_sub, sub_eq_zero, ← hagree]
      symm
      rw [MvPowerSeries.coeff_apply]
      simp only [L, hp, ite_true]
    have : IsAdicComplete J T :=
      { toIsHausdorff := hhaus, toIsPrecomplete := hprec }
    exact ⟨AdicCompletion.equivOfQuotientEquiv (A := K) m J e he⟩
  obtain ⟨e₁⟩ := hloc
  obtain ⟨e₂⟩ := hseries
  exact ⟨e₁.trans e₂⟩

end

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families
