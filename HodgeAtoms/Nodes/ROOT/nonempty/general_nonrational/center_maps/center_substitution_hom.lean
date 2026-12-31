module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.MvPowerSeries.Basic

public section

open scoped Classical BigOperators

namespace HodgeAtoms

/-- Abstract center coefficient substitution ring homomorphism on a subring of polynomial-coefficient
Novikov series, given a finite-fiber pushforward `pushZ : MZ →+ MY`, an integer degree `ρ : MZ →+ ℤ`,
target bulk coordinates `xVal`, and a multiplicative divisor weight `χ` on curve classes. -/
@[blueprint "ROOT.nonempty.general_nonrational.center_maps.center_substitution_hom"]
theorem centerSubstitutionHom
    {MZ MY IZ σt : Type*} [AddCommMonoid MZ] [AddCommMonoid MY] [Fintype σt]
    (energyZ : MZ →+ ℝ) (energyY : MY →+ ℝ)
    (hposY : ∀ β : MY, β ≠ 0 → 0 < energyY β)
    (hfinY : ∀ E : ℝ, {β : MY | energyY β ≤ E}.Finite)
    (pushZ : MZ →+ MY)
    (hfib : ∀ β : MY, {δ : MZ | pushZ δ = β}.Finite)
    (ρ : MZ →+ ℤ) (step : ℤ)
    (CZ : Subring (TauCeti.NovikovSeries (MvPowerSeries IZ ℂ) MZ energyZ))
    (hCZ : ∀ f ∈ CZ, ∀ δ : MZ, f.coeff δ ∈
      (MvPolynomial.coeToMvPowerSeries.ringHom : MvPolynomial IZ ℂ →+* MvPowerSeries IZ ℂ).range)
    (xVal : IZ → MvPowerSeries σt (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energyY))
    (χ : MZ → MvPowerSeries σt (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energyY))
    (hχ_mult : χ 0 = 1 ∧ ∀ δ₁ δ₂, χ (δ₁ + δ₂) = χ δ₁ * χ δ₂) :
    let K := LaurentSeries ℂ
    letI : Field K := inferInstanceAs (Field (LaurentSeries ℂ))
    letI : Algebra ℂ K := inferInstanceAs (Algebra ℂ (LaurentSeries ℂ))
    letI : CharZero K :=
      charZero_of_injective_algebraMap (algebraMap ℂ (LaurentSeries ℂ)).injective
    let B := TauCeti.NovikovSeries K MY energyY
    letI : CommRing B := TauCeti.NovikovSeries.instCommRing
    letI : Algebra ℂ B := TauCeti.NovikovSeries.instAlgebra
    let S := MvPowerSeries σt B
    letI : CommRing S := MvPowerSeries.instCommRing
    ∃ ψ : ↥CZ →+* S,
      ∀ (f : ↥CZ) (p : MZ → MvPolynomial IZ ℂ),
        (∀ δ, MvPolynomial.coeToMvPowerSeries.ringHom (p δ) = f.1.coeff δ) →
        ∀ (J : σt →₀ ℕ) (βY : MY),
        let term (δ : MZ) : S :=
          MvPowerSeries.C (σ := σt) (R := B) (TauCeti.NovikovSeries.single (pushZ δ)
            (HahnSeries.single (step * ρ δ) (1 : ℂ))) *
            MvPolynomial.eval₂ ((MvPowerSeries.C (σ := σt) (R := B)).comp (algebraMap ℂ B))
              xVal (p δ) * χ δ
        {δ : MZ | (MvPowerSeries.coeff J (term δ)).coeff βY ≠ 0}.Finite ∧
          (MvPowerSeries.coeff J (ψ f)).coeff βY =
            ∑ᶠ δ : MZ, (MvPowerSeries.coeff J (term δ)).coeff βY := by
  classical
  intro K B S
  let : Field K := inferInstanceAs (Field (LaurentSeries ℂ))
  let : Algebra ℂ K := inferInstanceAs (Algebra ℂ (LaurentSeries ℂ))
  let : CharZero K :=
    charZero_of_injective_algebraMap (algebraMap ℂ (LaurentSeries ℂ)).injective
  let : CommRing B := TauCeti.NovikovSeries.instCommRing
  let : Algebra ℂ B := TauCeti.NovikovSeries.instAlgebra
  let : CommRing S := MvPowerSeries.instCommRing
  have henergyY_nonneg : ∀ β : MY, 0 ≤ energyY β := fun β => by
    by_cases hβ : β = 0
    · rw [hβ, map_zero]
    · exact (hposY β hβ).le
  have hantiY : ∀ βY : MY, {q : MY × MY | q.1 + q.2 = βY}.Finite := fun βY => by
    refine ((hfinY (energyY βY)).prod (hfinY (energyY βY))).subset ?_
    rintro ⟨a, b⟩ hab
    have hsum : energyY a + energyY b = energyY βY := by rw [← map_add]; exact congrArg energyY hab
    exact ⟨show energyY a ≤ energyY βY by linarith [henergyY_nonneg b],
      show energyY b ≤ energyY βY by linarith [henergyY_nonneg a]⟩
  have hfinPull : ∀ βY : MY, {δ : MZ | energyY (pushZ δ) ≤ energyY βY}.Finite := fun βY => by
    have hsub : {δ : MZ | energyY (pushZ δ) ≤ energyY βY} ⊆
        ⋃ β ∈ {β : MY | energyY β ≤ energyY βY}, {δ : MZ | pushZ δ = β} :=
      fun δ hδ => Set.mem_biUnion hδ rfl
    exact ((hfinY (energyY βY)).biUnion fun β _ => hfib β).subset hsub
  have hp_spec : ∀ (f : ↥CZ) (δ : MZ),
      (MvPolynomial.coeToMvPowerSeries.ringHom : MvPolynomial IZ ℂ →+* MvPowerSeries IZ ℂ)
        (Classical.choose (hCZ f.1 f.2 δ)) = f.1.coeff δ :=
    fun f δ => Classical.choose_spec (hCZ f.1 f.2 δ)
  have hp_inj : Function.Injective
      (MvPolynomial.coeToMvPowerSeries.ringHom : MvPolynomial IZ ℂ →+* MvPowerSeries IZ ℂ) := by
    intro p q h
    ext m
    exact congrArg (MvPowerSeries.coeff m) h
  let mkTerm (f : ↥CZ) (δ : MZ) : S :=
    MvPowerSeries.C (σ := σt) (R := B) (TauCeti.NovikovSeries.single (pushZ δ)
      (HahnSeries.single (step * ρ δ) (1 : ℂ))) *
      MvPolynomial.eval₂ ((MvPowerSeries.C (σ := σt) (R := B)).comp (algebraMap ℂ B))
        xVal (Classical.choose (hCZ f.1 f.2 δ)) * χ δ
  have hterm_zero_of_gt : ∀ (f : ↥CZ) (J : σt →₀ ℕ) (βY : MY) (δ : MZ),
      energyY βY < energyY (pushZ δ) → (MvPowerSeries.coeff J (mkTerm f δ)).coeff βY = 0 := by
    intro f J βY δ hgt
    dsimp only [mkTerm]
    rw [mul_assoc, MvPowerSeries.coeff_C_mul, TauCeti.NovikovSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro q hq
    have hq_add : q.1 + q.2 = βY := ((Set.Finite.mem_toFinset _).mp hq).1
    have hne : q.1 ≠ pushZ δ := by
      intro heq
      have hsum : energyY (pushZ δ) + energyY q.2 = energyY βY := by
        rw [← heq, ← map_add, hq_add]
      linarith [henergyY_nonneg q.2]
    rw [TauCeti.NovikovSeries.coeff_single_of_ne hne, zero_mul]
  have hterm_supp : ∀ (f : ↥CZ) (J : σt →₀ ℕ) (βY : MY),
      {δ : MZ | (MvPowerSeries.coeff J (mkTerm f δ)).coeff βY ≠ 0} ⊆
        {δ : MZ | energyY (pushZ δ) ≤ energyY βY} := by
    intro f J βY δ hne
    by_contra hle
    exact hne (hterm_zero_of_gt f J βY δ (lt_of_not_ge hle))
  have hterm_fin : ∀ (f : ↥CZ) (J : σt →₀ ℕ) (βY : MY),
      {δ : MZ | (MvPowerSeries.coeff J (mkTerm f δ)).coeff βY ≠ 0}.Finite :=
    fun f J βY => (hfinPull βY).subset (hterm_supp f J βY)
  have hcoeff_single_sum : ∀ (f : ↥CZ) (J : σt →₀ ℕ) (βY : MY) (Fsub : Finset MZ),
      (∀ δ, energyY (pushZ δ) ≤ energyY βY → δ ∈ Fsub) →
      ∑ δ ∈ Fsub, (MvPowerSeries.coeff J (mkTerm f δ)).coeff βY =
        ∑ᶠ δ : MZ, (MvPowerSeries.coeff J (mkTerm f δ)).coeff βY := by
    intro f J βY Fsub hFsub
    symm
    apply finsum_eq_sum_of_support_subset
    intro δ hδ
    exact Finset.mem_coe.mpr (hFsub δ (hterm_supp f J βY hδ))
  let ψFun (f : ↥CZ) : S := fun J =>
    { coeff := fun βY => ∑ δ ∈ (hfinPull βY).toFinset, (MvPowerSeries.coeff J (mkTerm f δ)).coeff βY
      finite_lt := fun E => (hfinY E).subset fun β hβ => hβ.2.le }
  have hψFun_coeff : ∀ f J βY,
      (MvPowerSeries.coeff J (ψFun f)).coeff βY =
        ∑ᶠ δ : MZ, (MvPowerSeries.coeff J (mkTerm f δ)).coeff βY := by
    intro f J βY
    change ∑ δ ∈ (hfinPull βY).toFinset, (MvPowerSeries.coeff J (mkTerm f δ)).coeff βY = _
    exact hcoeff_single_sum f J βY (hfinPull βY).toFinset
      (fun δ hδ => (Set.Finite.mem_toFinset _).mpr hδ)
  have hψFun_sum : ∀ f J βY (Fsub : Finset MZ),
      (∀ δ, energyY (pushZ δ) ≤ energyY βY → δ ∈ Fsub) →
      (MvPowerSeries.coeff J (ψFun f)).coeff βY =
        ∑ δ ∈ Fsub, (MvPowerSeries.coeff J (mkTerm f δ)).coeff βY := by
    intro f J βY Fsub hFsub
    rw [hψFun_coeff, ← hcoeff_single_sum f J βY Fsub hFsub]
  let ψ : ↥CZ →+* S :=
    { toFun := ψFun
      map_zero' := by
        refine MvPowerSeries.ext fun J => TauCeti.NovikovSeries.ext fun βY => ?_
        rw [hψFun_coeff, map_zero, TauCeti.NovikovSeries.coeff_zero]
        apply finsum_eq_zero_of_forall_eq_zero
        intro δ
        have hp0 : Classical.choose (hCZ (0 : ↥CZ).1 (0 : ↥CZ).2 δ) = 0 :=
          hp_inj (by rw [hp_spec, map_zero]; exact TauCeti.NovikovSeries.coeff_zero δ)
        dsimp only [mkTerm]
        rw [hp0, MvPolynomial.eval₂_zero, mul_zero, zero_mul, map_zero,
          TauCeti.NovikovSeries.coeff_zero]
      map_one' := by
        refine MvPowerSeries.ext fun J => TauCeti.NovikovSeries.ext fun βY => ?_
        rw [hψFun_sum 1 J βY ((hfinPull βY).toFinset)
          (fun δ hδ => (Set.Finite.mem_toFinset _).mpr hδ)]
        have h0mem : (0 : MZ) ∈ (hfinPull βY).toFinset :=
          (Set.Finite.mem_toFinset _).mpr (by simpa [map_zero] using henergyY_nonneg βY)
        rw [Finset.sum_eq_single (0 : MZ)]
        · have hp1 : Classical.choose (hCZ (1 : ↥CZ).1 (1 : ↥CZ).2 0) = 1 :=
            hp_inj (by rw [hp_spec, map_one]; simp)
          have hterm1 : mkTerm 1 0 = 1 := by
            dsimp only [mkTerm]
            rw [hp1, map_zero, map_zero, mul_zero,
              show (HahnSeries.single (0 : ℤ) (1 : ℂ) : K) = 1 from rfl,
              TauCeti.NovikovSeries.single_zero_one, map_one, MvPolynomial.eval₂_one,
              one_mul, one_mul, hχ_mult.1]
          rw [hterm1]
        · intro δ _ hδ0
          have hp0 : Classical.choose (hCZ (1 : ↥CZ).1 (1 : ↥CZ).2 δ) = 0 :=
            hp_inj (by rw [hp_spec, map_zero]; simp [hδ0])
          dsimp only [mkTerm]
          rw [hp0, MvPolynomial.eval₂_zero, mul_zero, zero_mul, map_zero,
            TauCeti.NovikovSeries.coeff_zero]
        · intro hnot; exact absurd h0mem hnot
      map_add' := fun f g => by
        refine MvPowerSeries.ext fun J => TauCeti.NovikovSeries.ext fun βY => ?_
        rw [map_add, TauCeti.NovikovSeries.coeff_add,
          hψFun_sum (f + g) J βY ((hfinPull βY).toFinset) (fun δ hδ => (Set.Finite.mem_toFinset _).mpr hδ),
          hψFun_sum f J βY ((hfinPull βY).toFinset) (fun δ hδ => (Set.Finite.mem_toFinset _).mpr hδ),
          hψFun_sum g J βY ((hfinPull βY).toFinset) (fun δ hδ => (Set.Finite.mem_toFinset _).mpr hδ),
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun δ _ => ?_
        have hpadd : Classical.choose (hCZ (f + g).1 (f + g).2 δ) =
            Classical.choose (hCZ f.1 f.2 δ) + Classical.choose (hCZ g.1 g.2 δ) :=
          hp_inj (by rw [hp_spec, map_add, hp_spec, hp_spec]; exact TauCeti.NovikovSeries.coeff_add f.1 g.1 δ)
        have hterm_add : mkTerm (f + g) δ = mkTerm f δ + mkTerm g δ := by
          dsimp only [mkTerm]
          rw [hpadd, MvPolynomial.eval₂_add]
          ring
        rw [hterm_add, map_add, TauCeti.NovikovSeries.coeff_add]
      map_mul' := fun f g => by
        refine MvPowerSeries.ext fun J => TauCeti.NovikovSeries.ext fun βY => ?_
        let Fset := (hfinPull βY).toFinset
        have hmul_B : ∀ u v : B, (u * v).coeff βY =
            ∑ q ∈ (hantiY βY).toFinset, u.coeff q.1 * v.coeff q.2 := by
          intro u v
          rw [TauCeti.NovikovSeries.coeff_mul]
          refine Finset.sum_subset ?_ ?_
          · intro q hq
            exact (Set.Finite.mem_toFinset _).mpr ((Set.Finite.mem_toFinset _).mp hq).1
          · intro q hq hnot
            have hq_add : q.1 + q.2 = βY := (Set.Finite.mem_toFinset _).mp hq
            by_contra hne
            exact hnot ((Set.Finite.mem_toFinset _).mpr
              ⟨hq_add, left_ne_zero_of_mul hne, right_ne_zero_of_mul hne⟩)
        have hF_sub : ∀ q ∈ (hantiY βY).toFinset,
            (∀ δ, energyY (pushZ δ) ≤ energyY q.1 → δ ∈ Fset) ∧
            (∀ δ, energyY (pushZ δ) ≤ energyY q.2 → δ ∈ Fset) := by
          intro q hq
          have hq_add : q.1 + q.2 = βY := (Set.Finite.mem_toFinset _).mp hq
          have hsum : energyY q.1 + energyY q.2 = energyY βY := by rw [← map_add, hq_add]
          exact ⟨fun δ hδ => (Set.Finite.mem_toFinset _).mpr
                   (show energyY (pushZ δ) ≤ energyY βY by linarith [henergyY_nonneg q.2]),
                 fun δ hδ => (Set.Finite.mem_toFinset _).mpr
                   (show energyY (pushZ δ) ≤ energyY βY by linarith [henergyY_nonneg q.1])⟩
        have hRHS : (MvPowerSeries.coeff J (ψFun f * ψFun g)).coeff βY =
            ∑ δ₁ ∈ Fset, ∑ δ₂ ∈ Fset,
              (MvPowerSeries.coeff J (mkTerm f δ₁ * mkTerm g δ₂)).coeff βY := by
          rw [MvPowerSeries.coeff_mul, TauCeti.NovikovSeries.coeff_sum]
          calc ∑ p ∈ Finset.HasAntidiagonal.antidiagonal J,
                (MvPowerSeries.coeff p.1 (ψFun f) * MvPowerSeries.coeff p.2 (ψFun g)).coeff βY
              = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal J, ∑ q ∈ (hantiY βY).toFinset,
                  (MvPowerSeries.coeff p.1 (ψFun f)).coeff q.1 *
                    (MvPowerSeries.coeff p.2 (ψFun g)).coeff q.2 := by
                  refine Finset.sum_congr rfl fun p _ => hmul_B _ _
            _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal J, ∑ q ∈ (hantiY βY).toFinset,
                  (∑ δ₁ ∈ Fset, (MvPowerSeries.coeff p.1 (mkTerm f δ₁)).coeff q.1) *
                    (∑ δ₂ ∈ Fset, (MvPowerSeries.coeff p.2 (mkTerm g δ₂)).coeff q.2) := by
                  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q hq => ?_
                  rw [hψFun_sum f p.1 q.1 Fset (hF_sub q hq).1,
                      hψFun_sum g p.2 q.2 Fset (hF_sub q hq).2]
            _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal J, ∑ q ∈ (hantiY βY).toFinset,
                  ∑ δ₁ ∈ Fset, ∑ δ₂ ∈ Fset,
                    (MvPowerSeries.coeff p.1 (mkTerm f δ₁)).coeff q.1 *
                      (MvPowerSeries.coeff p.2 (mkTerm g δ₂)).coeff q.2 := by
                  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun δ₁ _ => Finset.mul_sum _ _ _
            _ = ∑ δ₁ ∈ Fset, ∑ δ₂ ∈ Fset,
                  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal J, ∑ q ∈ (hantiY βY).toFinset,
                    (MvPowerSeries.coeff p.1 (mkTerm f δ₁)).coeff q.1 *
                      (MvPowerSeries.coeff p.2 (mkTerm g δ₂)).coeff q.2 := by
                  calc ∑ p ∈ Finset.HasAntidiagonal.antidiagonal J, ∑ q ∈ (hantiY βY).toFinset,
                        ∑ δ₁ ∈ Fset, ∑ δ₂ ∈ Fset,
                          (MvPowerSeries.coeff p.1 (mkTerm f δ₁)).coeff q.1 *
                            (MvPowerSeries.coeff p.2 (mkTerm g δ₂)).coeff q.2
                      = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal J, ∑ δ₁ ∈ Fset,
                          ∑ q ∈ (hantiY βY).toFinset, ∑ δ₂ ∈ Fset,
                            (MvPowerSeries.coeff p.1 (mkTerm f δ₁)).coeff q.1 *
                              (MvPowerSeries.coeff p.2 (mkTerm g δ₂)).coeff q.2 :=
                        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                    _ = ∑ δ₁ ∈ Fset, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal J,
                          ∑ q ∈ (hantiY βY).toFinset, ∑ δ₂ ∈ Fset,
                            (MvPowerSeries.coeff p.1 (mkTerm f δ₁)).coeff q.1 *
                              (MvPowerSeries.coeff p.2 (mkTerm g δ₂)).coeff q.2 := Finset.sum_comm
                    _ = ∑ δ₁ ∈ Fset, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal J,
                          ∑ δ₂ ∈ Fset, ∑ q ∈ (hantiY βY).toFinset,
                            (MvPowerSeries.coeff p.1 (mkTerm f δ₁)).coeff q.1 *
                              (MvPowerSeries.coeff p.2 (mkTerm g δ₂)).coeff q.2 :=
                        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                    _ = ∑ δ₁ ∈ Fset, ∑ δ₂ ∈ Fset,
                          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal J, ∑ q ∈ (hantiY βY).toFinset,
                            (MvPowerSeries.coeff p.1 (mkTerm f δ₁)).coeff q.1 *
                              (MvPowerSeries.coeff p.2 (mkTerm g δ₂)).coeff q.2 :=
                        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ δ₁ ∈ Fset, ∑ δ₂ ∈ Fset,
                  (MvPowerSeries.coeff J (mkTerm f δ₁ * mkTerm g δ₂)).coeff βY := by
                  refine Finset.sum_congr rfl fun δ₁ _ => Finset.sum_congr rfl fun δ₂ _ => ?_
                  rw [MvPowerSeries.coeff_mul, TauCeti.NovikovSeries.coeff_sum]
                  refine Finset.sum_congr rfl fun p _ => (hmul_B _ _).symm
        have hterm_mul_eq : ∀ δ₁ δ₂ : MZ,
            mkTerm f δ₁ * mkTerm g δ₂ =
              MvPowerSeries.C (σ := σt) (R := B) (TauCeti.NovikovSeries.single (pushZ (δ₁ + δ₂))
                (HahnSeries.single (step * ρ (δ₁ + δ₂)) (1 : ℂ))) *
                MvPolynomial.eval₂ ((MvPowerSeries.C (σ := σt) (R := B)).comp (algebraMap ℂ B))
                  xVal (Classical.choose (hCZ f.1 f.2 δ₁) * Classical.choose (hCZ g.1 g.2 δ₂)) *
                χ (δ₁ + δ₂) := by
          intro δ₁ δ₂
          dsimp only [mkTerm]
          have hqmul :
              (TauCeti.NovikovSeries.single (N := energyY) (pushZ δ₁)
                  (HahnSeries.single (step * ρ δ₁) (1 : ℂ)) : B) *
                (TauCeti.NovikovSeries.single (N := energyY) (pushZ δ₂)
                  (HahnSeries.single (step * ρ δ₂) (1 : ℂ)) : B) =
                (TauCeti.NovikovSeries.single (N := energyY) (pushZ (δ₁ + δ₂))
                  (HahnSeries.single (step * ρ (δ₁ + δ₂)) (1 : ℂ)) : B) := by
            rw [TauCeti.NovikovSeries.single_mul_single, HahnSeries.single_mul_single,
              one_mul, map_add, map_add, mul_add]
          rw [MvPolynomial.eval₂_mul, hχ_mult.2 δ₁ δ₂, ← hqmul, map_mul]
          ring
        have hpair_zero : ∀ δ₁ δ₂ : MZ, δ₁ + δ₂ ∉ Fset →
            (MvPowerSeries.coeff J (mkTerm f δ₁ * mkTerm g δ₂)).coeff βY = 0 := by
          intro δ₁ δ₂ hnot
          have hgt : energyY βY < energyY (pushZ (δ₁ + δ₂)) :=
            lt_of_not_ge (mt (Set.Finite.mem_toFinset (hfinPull βY)).mpr hnot)
          rw [hterm_mul_eq, mul_assoc, MvPowerSeries.coeff_C_mul, TauCeti.NovikovSeries.coeff_mul]
          apply Finset.sum_eq_zero
          intro q hq
          have hq_add : q.1 + q.2 = βY := ((Set.Finite.mem_toFinset _).mp hq).1
          have hne : q.1 ≠ pushZ (δ₁ + δ₂) := by
            intro heq
            have hsum : energyY (pushZ (δ₁ + δ₂)) + energyY q.2 = energyY βY := by
              rw [← heq, ← map_add, hq_add]
            linarith [henergyY_nonneg q.2]
          rw [TauCeti.NovikovSeries.coeff_single_of_ne hne, zero_mul]
        have hgroup : ∑ δ₁ ∈ Fset, ∑ δ₂ ∈ Fset,
              (MvPowerSeries.coeff J (mkTerm f δ₁ * mkTerm g δ₂)).coeff βY =
            ∑ δ ∈ Fset, ∑ q ∈ (Fset ×ˢ Fset).filter (fun q => q.1 + q.2 = δ),
              (MvPowerSeries.coeff J (mkTerm f q.1 * mkTerm g q.2)).coeff βY := by
          rw [← Finset.sum_product']
          have hpart := Finset.sum_fiberwise_of_maps_to
            (s := (Fset ×ˢ Fset).filter (fun q => q.1 + q.2 ∈ Fset))
            (t := Fset) (g := fun q : MZ × MZ => q.1 + q.2)
            (fun q hq => (Finset.mem_filter.mp hq).2)
            (f := fun q : MZ × MZ => (MvPowerSeries.coeff J (mkTerm f q.1 * mkTerm g q.2)).coeff βY)
          rw [← Finset.sum_subset (Finset.filter_subset _ _) (fun q hq hnot => by
            apply hpair_zero q.1 q.2
            intro hmem
            exact hnot (Finset.mem_filter.mpr ⟨hq, hmem⟩))]
          rw [← hpart]
          refine Finset.sum_congr rfl fun δ hδ => Finset.sum_congr ?_ fun _ _ => rfl
          ext q
          simp only [Finset.mem_filter, and_assoc]
          exact ⟨fun ⟨hq, _, hadd⟩ => ⟨hq, hadd⟩, fun ⟨hq, hadd⟩ => ⟨hq, hadd ▸ hδ, hadd⟩⟩
        rw [hRHS, hgroup, hψFun_sum (f * g) J βY Fset (fun δ hδ => (Set.Finite.mem_toFinset _).mpr hδ)]
        refine Finset.sum_congr rfl fun δ hδ => ?_
        have hδ_le : energyY (pushZ δ) ≤ energyY βY := (Set.Finite.mem_toFinset _).mp hδ
        have hpmul : Classical.choose (hCZ (f * g).1 (f * g).2 δ) =
            ∑ q ∈ (Fset ×ˢ Fset).filter (fun q => q.1 + q.2 = δ),
              Classical.choose (hCZ f.1 f.2 q.1) * Classical.choose (hCZ g.1 g.2 q.2) := by
          apply hp_inj
          rw [hp_spec, map_sum]
          change (f.1 * g.1).coeff δ = _
          rw [TauCeti.NovikovSeries.coeff_mul]
          have hsub : (TauCeti.NovikovSeries.finite_setOf_add_eq f.1 g.1 δ).toFinset ⊆
              (Fset ×ˢ Fset).filter (fun q => q.1 + q.2 = δ) := by
            intro q hq
            have hq_add : q.1 + q.2 = δ := ((Set.Finite.mem_toFinset _).mp hq).1
            have hsum : energyY (pushZ q.1) + energyY (pushZ q.2) = energyY (pushZ δ) := by
              rw [← map_add, ← map_add, hq_add]
            refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hq_add⟩
            · exact (Set.Finite.mem_toFinset _).mpr
                (show energyY (pushZ q.1) ≤ energyY βY by linarith [henergyY_nonneg (pushZ q.2)])
            · exact (Set.Finite.mem_toFinset _).mpr
                (show energyY (pushZ q.2) ≤ energyY βY by linarith [henergyY_nonneg (pushZ q.1)])
          symm
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun q _ => ?_
            rw [map_mul, hp_spec, hp_spec]
          · intro q hq hnot
            rw [map_mul, hp_spec, hp_spec]
            have hq_add : q.1 + q.2 = δ := (Finset.mem_filter.mp hq).2
            by_contra hne
            exact hnot ((Set.Finite.mem_toFinset _).mpr
              ⟨hq_add, left_ne_zero_of_mul hne, right_ne_zero_of_mul hne⟩)
        have hterm_fg : mkTerm (f * g) δ =
            ∑ q ∈ (Fset ×ˢ Fset).filter (fun q => q.1 + q.2 = δ), mkTerm f q.1 * mkTerm g q.2 := by
          conv_lhs => dsimp only [mkTerm]
          rw [hpmul, MvPolynomial.eval₂_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun q hq => ?_
          have hq_add : q.1 + q.2 = δ := (Finset.mem_filter.mp hq).2
          rw [hterm_mul_eq q.1 q.2, hq_add]
        rw [hterm_fg, map_sum, TauCeti.NovikovSeries.coeff_sum]
    }
  refine ⟨ψ, fun f p hp J βY => ?_⟩
  have hp_eq (δ : MZ) : p δ = Classical.choose (hCZ f.1 f.2 δ) :=
    hp_inj ((hp δ).trans (hp_spec f δ).symm)
  simp only [hp_eq]
  exact ⟨hterm_fin f J βY, hψFun_coeff f J βY⟩

end HodgeAtoms
