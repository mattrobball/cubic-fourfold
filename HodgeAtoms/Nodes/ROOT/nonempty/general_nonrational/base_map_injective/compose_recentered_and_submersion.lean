module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.divisor_character.formal_exp
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.recentered_pullback_complex_pairings
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion

public section

open scoped BigOperators Classical

namespace HodgeAtoms

/-- `composeRecenteredAndSubmersion` with an arbitrary field `K` containing `ℂ` in place of the
field of Laurent series. -/
private theorem composeRecenteredAndSubmersion_field
    {K : Type} [Field K] [Algebra ℂ K]
    {MY : Type} [AddCommMonoid MY]
    (energy : MY →+ ℝ)
    (hpos : ∀ β : MY, β ≠ 0 → 0 < energy β)
    (hfin : ∀ E : ℝ, {β : MY | energy β ≤ E}.Finite)
    (m s : ℕ) (hms : m ≤ s)
    (V : Type) [instV : Fintype V]
    (τS : Fin (s + 1) → MvPowerSeries V (TauCeti.NovikovSeries K MY energy))
    (a_div : Fin m → ℂ)
    (ha_div : ∀ j : Fin m,
      (MvPowerSeries.coeff (0 : V →₀ ℕ) (τS ⟨j.1 + 1, by omega⟩)).coeff 0 =
        algebraMap ℂ K (a_div j))
    (hrank : LinearIndependent K (fun i : Fin (s + 1) => fun α : V =>
      (MvPowerSeries.coeff (Finsupp.single α 1) (τS i)).coeff 0))
    (pairing : Fin m → MY →+ ℂ)
    (CY_sub RY_sub : Subring (TauCeti.NovikovSeries
      (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ) MY energy))
    (hCY_mem : ∀ a, a ∈ CY_sub ↔ ∀ β, a.coeff β ∈
      (MvPolynomial.coeToMvPowerSeries.ringHom :
        MvPolynomial (Option {i : Fin (s + 1) // m < i.val}) ℂ →+*
          MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ).range)
    (hRY_le : RY_sub ≤ CY_sub) :
    let IY := Option {i : Fin (s + 1) // m < i.val}
    let B := TauCeti.NovikovSeries K MY energy
    let coeffB := (algebraMap K B).comp (algebraMap ℂ K)
    let S := MvPowerSeries V B
    let x_idx : IY → Fin (s + 1) := fun
      | none => 0
      | some i => i.1
    let d_idx : Fin m → Fin (s + 1) := fun j => ⟨j.1 + 1, by omega⟩
    ∀ (Exp : S → S),
      (∀ f : S, (MvPowerSeries.coeff 0 f).coeff 0 = 0 →
        ∀ (γ : MY) (J : V →₀ ℕ), ∃ N : ℕ,
          (∀ k, N ≤ k → (MvPowerSeries.coeff J (f ^ k)).coeff γ = 0) ∧
          (MvPowerSeries.coeff J (Exp f)).coeff γ =
            ∑ k ∈ Finset.range N, (MvPowerSeries.coeff J (f ^ k)).coeff γ * (k.factorial : K)⁻¹) →
      ∃ ψ : ↥CY_sub →+* S, Function.Injective ψ ∧
      Function.Injective (ψ.comp (Subring.inclusion hRY_le)) ∧
      ∀ (f : ↥CY_sub) (p : MY → MvPolynomial IY ℂ)
        (_hp : ∀ β, (p β : MvPowerSeries IY ℂ) = f.1.coeff β)
        (β₀ : MY) (J : V →₀ ℕ),
        let P (β : MY) : S :=
          MvPolynomial.eval₂ (MvPowerSeries.C.comp coeffB)
            (fun v => τS (x_idx v)) (p β)
        let divArg (β : MY) : S :=
          ∑ j : Fin m, τS (d_idx j) * MvPowerSeries.C (coeffB (pairing j β))
        let a₀ (β : MY) : ℂ := ∑ j : Fin m, a_div j * pairing j β
        let divExp (β : MY) : S :=
          MvPowerSeries.C (coeffB (Complex.exp (a₀ β))) *
            Exp (divArg β - MvPowerSeries.C (coeffB (a₀ β)))
        let term (β : MY) : S :=
          MvPowerSeries.C (TauCeti.NovikovSeries.single β 1) * (P β * divExp β)
        {β : MY | (MvPowerSeries.coeff J (term β)).coeff β₀ ≠ 0}.Finite ∧
        (MvPowerSeries.coeff J (ψ f)).coeff β₀ =
          ∑ᶠ β : MY, (MvPowerSeries.coeff J (term β)).coeff β₀ := by
  intro IY B coeffB S x_idx d_idx Exp hExp_spec
  let : CharZero K :=
    charZero_of_injective_algebraMap (RingHom.injective (algebraMap ℂ K))
  have halg : ∀ z : ℂ, algebraMap ℂ B z = coeffB z := fun z =>
    (TauCeti.NovikovSeries.algebraMap_apply (R := K) (S := ℂ) (H := MY)
      (N := energy) z).trans
      (TauCeti.NovikovSeries.algebraMap_apply (R := K) (S := K)
        (H := MY) (N := energy) (algebraMap ℂ K z)).symm
  have henergy_nonneg : ∀ β : MY, 0 ≤ energy β := by
    intro β
    rcases eq_or_ne β 0 with rfl | hne
    · rw [map_zero]
    · exact (hpos β hne).le
  -- Helper: Novikov multiplication over finite energy sublevel product
  have hmul_coeff_eq : ∀ {R : Type} [NonUnitalNonAssocSemiring R]
      (a b : TauCeti.NovikovSeries R MY energy) (γ : MY),
      (a * b).coeff γ =
        ∑ q ∈ (hfin (energy γ)).toFinset ×ˢ (hfin (energy γ)).toFinset,
          if q.1 + q.2 = γ then a.coeff q.1 * b.coeff q.2 else 0 := by
    intro R _ a b γ
    rw [TauCeti.NovikovSeries.coeff_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_subset ?_ ?_
    · intro p hp
      have hp' := (TauCeti.NovikovSeries.finite_setOf_add_eq a b γ).mem_toFinset.mp hp
      have hsum : energy p.1 + energy p.2 = energy γ := by rw [← map_add, hp'.1]
      have h1 : energy p.1 ≤ energy γ := by linarith [henergy_nonneg p.2]
      have h2 : energy p.2 ≤ energy γ := by linarith [henergy_nonneg p.1]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨(hfin _).mem_toFinset.mpr h1, (hfin _).mem_toFinset.mpr h2⟩,
          hp'.1⟩
    · intro p hp hnot
      have hp_eq : p.1 + p.2 = γ := (Finset.mem_filter.mp hp).2
      have hnot' : ¬ (p.1 + p.2 = γ ∧ a.coeff p.1 ≠ 0 ∧ b.coeff p.2 ≠ 0) := fun h =>
        hnot ((TauCeti.NovikovSeries.finite_setOf_add_eq a b γ).mem_toFinset.mpr h)
      by_cases ha : a.coeff p.1 = 0
      · simp [ha]
      · by_cases hb : b.coeff p.2 = 0
        · simp [hb]
        · exact absurd ⟨hp_eq, ha, hb⟩ hnot'
  -- 1. Identify CY_sub with TauCeti.NovikovSeries (MvPolynomial IY ℂ) MY energy
  let toPolyFun : ↥CY_sub → TauCeti.NovikovSeries (MvPolynomial IY ℂ) MY energy := fun f =>
    { coeff := fun β => ((hCY_mem f.1).mp f.2 β).choose
      finite_lt := fun E => by
        refine (f.1.finite_lt E).subset ?_
        intro β hβ
        refine ⟨fun h0 => hβ.1 ?_, hβ.2⟩
        apply MvPolynomial.coe_injective
        rw [MvPolynomial.coe_zero, ← h0]
        exact ((hCY_mem f.1).mp f.2 β).choose_spec }
  let toPolyRing : ↥CY_sub →+* TauCeti.NovikovSeries (MvPolynomial IY ℂ) MY energy :=
    { toFun := toPolyFun
      map_one' := by
        apply TauCeti.NovikovSeries.ext; intro β
        apply MvPolynomial.coe_injective
        have hspec := ((hCY_mem (1 : ↥CY_sub).1).mp (1 : ↥CY_sub).2 β).choose_spec
        rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply] at hspec
        change (((toPolyFun 1).coeff β : MvPolynomial IY ℂ) : MvPowerSeries IY ℂ) = _
        rw [hspec]
        change (1 : TauCeti.NovikovSeries (MvPowerSeries IY ℂ) MY energy).coeff β =
          ((1 : TauCeti.NovikovSeries (MvPolynomial IY ℂ) MY energy).coeff β : MvPowerSeries IY ℂ)
        rw [TauCeti.NovikovSeries.coeff_one, TauCeti.NovikovSeries.coeff_one]
        split_ifs <;> simp
      map_zero' := by
        apply TauCeti.NovikovSeries.ext; intro β
        apply MvPolynomial.coe_injective
        have hspec := ((hCY_mem (0 : ↥CY_sub).1).mp (0 : ↥CY_sub).2 β).choose_spec
        rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply] at hspec
        change (((toPolyFun 0).coeff β : MvPolynomial IY ℂ) : MvPowerSeries IY ℂ) = _
        rw [hspec]
        simp
      map_add' := fun f g => by
        apply TauCeti.NovikovSeries.ext; intro β
        apply MvPolynomial.coe_injective
        have hfg := ((hCY_mem (f + g).1).mp (f + g).2 β).choose_spec
        have hf := ((hCY_mem f.1).mp f.2 β).choose_spec
        have hg := ((hCY_mem g.1).mp g.2 β).choose_spec
        rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply] at hfg hf hg
        change (((toPolyFun (f + g)).coeff β : MvPolynomial IY ℂ) : MvPowerSeries IY ℂ) =
          (((toPolyFun f + toPolyFun g).coeff β : MvPolynomial IY ℂ) : MvPowerSeries IY ℂ)
        rw [hfg, TauCeti.NovikovSeries.coeff_add, MvPolynomial.coe_add, hf, hg]
        rfl
      map_mul' := fun f g => by
        apply TauCeti.NovikovSeries.ext; intro β
        apply MvPolynomial.coe_injective
        have hfg := ((hCY_mem (f * g).1).mp (f * g).2 β).choose_spec
        rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply] at hfg
        change (((toPolyFun (f * g)).coeff β : MvPolynomial IY ℂ) : MvPowerSeries IY ℂ) =
          (((toPolyFun f * toPolyFun g).coeff β : MvPolynomial IY ℂ) : MvPowerSeries IY ℂ)
        rw [hfg]
        change (f.1 * g.1).coeff β =
          MvPolynomial.coeToMvPowerSeries.ringHom ((toPolyFun f * toPolyFun g).coeff β)
        rw [hmul_coeff_eq (R := MvPowerSeries IY ℂ) f.1 g.1 β,
          hmul_coeff_eq (R := MvPolynomial IY ℂ) (toPolyFun f) (toPolyFun g) β, map_sum]
        apply Finset.sum_congr rfl
        intro q _
        split_ifs
        · rw [map_mul]
          have hf := ((hCY_mem f.1).mp f.2 q.1).choose_spec
          have hg := ((hCY_mem g.1).mp g.2 q.2).choose_spec
          exact congrArg₂ (· * ·) hf.symm hg.symm
        · simp }
  have htoPoly_inj : Function.Injective toPolyRing := by
    intro f g hfg
    apply Subtype.ext
    apply TauCeti.NovikovSeries.ext; intro β
    have hβ := congrArg (fun z => (z.coeff β : MvPowerSeries IY ℂ)) hfg
    have hf := ((hCY_mem f.1).mp f.2 β).choose_spec
    have hg := ((hCY_mem g.1).mp g.2 β).choose_spec
    exact hf.symm.trans (hβ.trans hg)
  have htoPoly_coeff : ∀ (f : ↥CY_sub) (p : MY → MvPolynomial IY ℂ),
      (∀ β, (p β : MvPowerSeries IY ℂ) = f.1.coeff β) →
      ∀ β, (toPolyRing f).coeff β = p β := by
    intro f p hp β
    apply MvPolynomial.coe_injective
    exact (((hCY_mem f.1).mp f.2 β).choose_spec).trans (hp β).symm
  -- 2. Apply recentered_pullback_complex_pairings
  let x₀ : IY → B := fun v => MvPowerSeries.constantCoeff (τS (x_idx v))
  let d₀ : Fin m → B := fun j => MvPowerSeries.constantCoeff (τS (d_idx j))
  have hd₀_const : ∀ j : Fin m, (d₀ j).coeff 0 = algebraMap ℂ K (a_div j) := fun j => by
    change (MvPowerSeries.coeff (0 : V →₀ ℕ) (τS (d_idx j))).coeff 0 = _
    exact ha_div j
  let Sm := MvPowerSeries (Fin m) B
  let cB : ℂ → B := fun z => TauCeti.NovikovSeries.single 0 (algebraMap ℂ K z)
  have hcB : ∀ z : ℂ, cB z = coeffB z := fun z =>
    (TauCeti.NovikovSeries.algebraMap_apply (R := K) (S := K)
      (H := MY) (N := energy) (algebraMap ℂ K z)).symm
  let u (β : MY) : Sm := ∑ j : Fin m, (MvPowerSeries.C (d₀ j - cB (a_div j)) +
    MvPowerSeries.X j) * MvPowerSeries.C (cB (pairing j β))
  -- The existing recentered map specifies a particular divisor weight. Keep that
  -- weight and its coefficient law together when eliminating the recentered result.
  obtain ⟨Exp_m, hExp_m_spec, hu_vanish, Ψ_rec, hΨ_rec_inj, hΨ_rec_eq⟩ :
      ∃ E : Sm → Sm,
        (∀ f : Sm, (MvPowerSeries.coeff 0 f).coeff 0 = 0 →
          ∀ (γ : MY) (J : Fin m →₀ ℕ), ∃ N : ℕ,
            (∀ k, N ≤ k → (MvPowerSeries.coeff J (f ^ k)).coeff γ = 0) ∧
            (MvPowerSeries.coeff J (E f)).coeff γ =
              ∑ k ∈ Finset.range N, (MvPowerSeries.coeff J (f ^ k)).coeff γ * (k.factorial : K)⁻¹) ∧
        (∀ β, (MvPowerSeries.coeff 0 (u β)).coeff 0 = 0) ∧
        ∃ Ψ : TauCeti.NovikovSeries (MvPolynomial IY ℂ) MY energy →+*
            MvPowerSeries (IY ⊕ Fin m) B, Function.Injective Ψ ∧
          ∀ f γ l, (MvPowerSeries.coeff l (Ψ f)).coeff γ =
            ∑ β ∈ (hfin (energy γ)).toFinset,
              let P : MvPowerSeries (IY ⊕ Fin m) B := ∑ j ∈ (f.coeff β).support,
                MvPowerSeries.C (cB ((f.coeff β).coeff j)) *
                  ∏ i, (MvPowerSeries.C (x₀ i) + MvPowerSeries.X (Sum.inl i)) ^ j i
              let F : Sm := MvPowerSeries.C (cB
                (Complex.exp (∑ j, a_div j * pairing j β))) * E (u β)
              let D : MvPowerSeries (IY ⊕ Fin m) B := fun l' =>
                if ∀ i : IY, l' (Sum.inl i) = 0 then
                  MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp l').2 F else 0
              (MvPowerSeries.coeff l (MvPowerSeries.C (TauCeti.NovikovSeries.single β 1) *
                (P * D))).coeff γ := by
    obtain ⟨hu, -, Ψ, hinj, hcoeff⟩ :=
      recentered_pullback_complex_pairings energy hpos hfin m x₀ d₀ a_div hd₀_const pairing
    exact ⟨_, (center_maps_formal_exp (K := K) energy hpos m).choose_spec.1, hu, Ψ, hinj, hcoeff⟩
  -- 3. Reindex IY ⊕ Fin m ≃ Fin (s + 1)
  let e_base : IY ⊕ Fin m ≃ Fin (s + 1) :=
    { toFun := fun
        | Sum.inl none => 0
        | Sum.inl (some i) => i.1
        | Sum.inr j => d_idx j
      invFun := fun i =>
        if h0 : i.1 = 0 then Sum.inl none
        else if hm : i.1 ≤ m then Sum.inr ⟨i.1 - 1, by omega⟩
        else Sum.inl (some ⟨i, by omega⟩)
      left_inv := by
        rintro ((_ | ⟨i, hi⟩) | ⟨j, _⟩)
        · simp
        · have h1 : i.1 ≠ 0 := by omega
          have h2 : ¬ i.1 ≤ m := by omega
          simp [h1, h2]
        · have h2 : j + 1 ≤ m := by omega
          simp [d_idx, h2]
      right_inv := by
        intro i
        have hi_lt := i.isLt
        by_cases h0 : i.1 = 0
        · simp [h0]; exact Fin.ext h0.symm
        · by_cases hm : i.1 ≤ m
          · simp only [h0, ↓reduceDIte, hm, d_idx]
            exact Fin.ext (by dsimp; omega)
          · simp [h0, hm] }
  have he_base_inl : ∀ v : IY, e_base (Sum.inl v) = x_idx v := by
    rintro (_ | i) <;> rfl
  have he_base_inr : ∀ j : Fin m, e_base (Sum.inr j) = d_idx j := fun _ => rfl
  let ren : MvPowerSeries (IY ⊕ Fin m) B ≃ₐ[B] MvPowerSeries (Fin (s + 1)) B :=
    MvPowerSeries.renameEquiv B e_base
  -- 4. Apply base_submersion_injective
  let η : Fin (s + 1) → S := fun a => τS a - MvPowerSeries.C (MvPowerSeries.constantCoeff (τS a))
  have hsubst : MvPowerSeries.HasSubst η :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (by intro a; simp [η])
  have hinj_subst : Function.Injective (MvPowerSeries.subst (R := B) η) := by
    let e := Fintype.equivFin V
    let ρ := MvPowerSeries.rename (R := B) e.toEmbedding
    have hcoeff (a : Fin (s + 1)) (v : V) :
        MvPowerSeries.coeff (Finsupp.single (e v) 1) (ρ (τS a)) =
          MvPowerSeries.coeff (Finsupp.single v 1) (τS a) := by
      simpa only [Finsupp.embDomain_eq_mapDomain, Finsupp.mapDomain_single,
        Equiv.toEmbedding_apply, ρ] using
        MvPowerSeries.coeff_embDomain_rename e.toEmbedding (τS a) (Finsupp.single v 1)
    have hrankFin : LinearIndependent K (fun a : Fin (s + 1) => fun v : Fin (Fintype.card V) =>
        (MvPowerSeries.coeff (Finsupp.single v 1) (ρ (τS a))).coeff 0) := by
      rw [Fintype.linearIndependent_iff] at hrank ⊢
      intro c hc
      apply hrank c
      funext v
      have hv := congrFun hc (e v)
      simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, hcoeff] using hv
    have hinjFin := (base_submersion_injective energy hpos (fun a => ρ (τS a)) hrankFin).2
    have hη (a : Fin (s + 1)) : ρ (η a) =
        ρ (τS a) - MvPowerSeries.C (MvPowerSeries.constantCoeff (ρ (τS a))) := by
      simp [ρ, η]
    have hcomp (H : MvPowerSeries (Fin (s + 1)) B) :
        MvPowerSeries.subst (fun a => ρ (τS a) -
          MvPowerSeries.C (MvPowerSeries.constantCoeff (ρ (τS a)))) H =
          ρ (MvPowerSeries.subst η H) := by
      simp_rw [← hη]
      dsimp only [ρ]
      simp only [MvPowerSeries.rename_eq_subst]
      exact (MvPowerSeries.subst_comp_subst_apply hsubst
        (MvPowerSeries.HasSubst.X_comp e.toEmbedding) H).symm
    intro H G hHG
    exact hinjFin ((hcomp H).trans ((congrArg ρ hHG).trans (hcomp G).symm))
  let substHom : MvPowerSeries (Fin (s + 1)) B →ₐ[B] S := MvPowerSeries.substAlgHom (R := B) hsubst
  have hsubstHom_apply : ∀ H : MvPowerSeries (Fin (s + 1)) B,
      substHom H = MvPowerSeries.subst η H := fun H => MvPowerSeries.substAlgHom_apply hsubst H
  let ψ : ↥CY_sub →+* S := substHom.toRingHom.comp (ren.toRingHom.comp (Ψ_rec.comp toPolyRing))
  have hψ_inj : Function.Injective ψ := by
    change Function.Injective (fun f => substHom (ren (Ψ_rec (toPolyRing f))))
    simp_rw [hsubstHom_apply]
    exact hinj_subst.comp (ren.injective.comp (hΨ_rec_inj.comp htoPoly_inj))
  -- 5. Key linear-combination lemma for `(coeff J (substHom H)).coeff γ`
  have hsubst_lin : ∀ (J : V →₀ ℕ) (γ : MY),
      ∃ (D_J : Finset (Fin (s + 1) →₀ ℕ)) (w : (Fin (s + 1) →₀ ℕ) → MY → K),
        ∀ H : MvPowerSeries (Fin (s + 1)) B,
          (MvPowerSeries.coeff J (substHom H)).coeff γ =
            ∑ d ∈ D_J, ∑ γ₁ ∈ (hfin (energy γ)).toFinset,
              (MvPowerSeries.coeff d H).coeff γ₁ * w d γ₁ := by
    intro J γ
    let oneB : B := @One.one B MulOneClass.toMulOne.toOne
    let ones : MvPowerSeries (Fin (s + 1)) B := fun _ => oneB
    have hfinD : (Function.support fun d : Fin (s + 1) →₀ ℕ =>
        MvPowerSeries.coeff J (d.prod fun a e => η a ^ e)).Finite := by
      have h := MvPowerSeries.coeff_subst_finite hsubst ones J
      refine h.subset ?_
      intro d hd
      simp only [Function.mem_support, ne_eq] at hd ⊢
      have h1 : MvPowerSeries.coeff d ones = oneB := rfl
      rw [h1, smul_eq_mul]
      exact fun h0 => hd ((one_mul _).symm.trans h0)
    let D_J := hfinD.toFinset
    let w : (Fin (s + 1) →₀ ℕ) → MY → K := fun d γ₁ =>
      ∑ γ₂ ∈ (hfin (energy γ)).toFinset,
        if γ₁ + γ₂ = γ then (MvPowerSeries.coeff J (d.prod fun a e => η a ^ e)).coeff γ₂ else 0
    refine ⟨D_J, w, fun H => ?_⟩
    have hcs : MvPowerSeries.coeff J (substHom H) =
        ∑ d ∈ D_J, MvPowerSeries.coeff d H * MvPowerSeries.coeff J (d.prod fun a e => η a ^ e) := by
      rw [hsubstHom_apply, MvPowerSeries.coeff_subst hsubst H J]
      rw [finsum_eq_sum_of_support_subset _ (s := D_J)]
      · apply Finset.sum_congr rfl; intro d _; rfl
      · intro d hd
        simp only [Function.mem_support, ne_eq, smul_eq_mul] at hd
        exact hfinD.mem_toFinset.mpr (right_ne_zero_of_mul hd)
    rw [hcs, TauCeti.NovikovSeries.coeff_sum]
    apply Finset.sum_congr rfl
    intro d _
    rw [hmul_coeff_eq (R := K) _ _ γ, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro γ₁ _
    dsimp [w]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro γ₂ _
    split_ifs <;> simp
  -- Helper: vanishing of `single β 1 * b` at `γ` when `energy γ < energy β`
  have hsingle_mul_zero : ∀ (β γ : MY) (b : B),
      energy γ < energy β → (TauCeti.NovikovSeries.single β 1 * b).coeff γ = 0 := by
    intro β γ b hlt
    rw [hmul_coeff_eq (R := K)]
    apply Finset.sum_eq_zero
    intro q _
    split_ifs with hq
    · by_cases h1 : q.1 = β
      · exfalso
        have hsum : energy β + energy q.2 = energy γ := by rw [← h1, ← map_add, hq]
        linarith [henergy_nonneg q.2]
      · rw [TauCeti.NovikovSeries.coeff_single_of_ne h1, zero_mul]
    · rfl
  -- Helper: `substHom (rename d_idx (Exp_m u)) = Exp (substHom (rename d_idx u))`
  have hsubst_exp : ∀ (u : MvPowerSeries (Fin m) B),
      (MvPowerSeries.coeff (0 : Fin m →₀ ℕ) u).coeff 0 = 0 →
      (MvPowerSeries.coeff (0 : V →₀ ℕ) (substHom (MvPowerSeries.rename d_idx u))).coeff 0 = 0 →
      substHom (MvPowerSeries.rename d_idx (Exp_m u)) =
        Exp (substHom (MvPowerSeries.rename d_idx u)) := by
    intro u hu0 hu'0
    apply MvPowerSeries.ext
    intro J
    apply TauCeti.NovikovSeries.ext
    intro γ
    obtain ⟨D_J, w, hlin⟩ := hsubst_lin J γ
    obtain ⟨N_rhs, hN_rhs_tail, hN_rhs_eq⟩ := hExp_spec _ hu'0 γ J
    have hcoeff_ren : ∀ (H : MvPowerSeries (Fin m) B) (d : Fin (s + 1) →₀ ℕ) (γ₁ : MY),
        ∃ N_d : ℕ,
          (∀ k, N_d ≤ k → (MvPowerSeries.coeff d (MvPowerSeries.rename d_idx (u ^ k))).coeff γ₁ = 0) ∧
          (MvPowerSeries.coeff d (MvPowerSeries.rename d_idx (Exp_m u))).coeff γ₁ =
            ∑ k ∈ Finset.range N_d,
              (MvPowerSeries.coeff d (MvPowerSeries.rename d_idx (u ^ k))).coeff γ₁ *
                ((Nat.factorial k : K)⁻¹) := by
      intro _ d γ₁
      by_cases hmem : ∃ e : Fin m →₀ ℕ, e.mapDomain d_idx = d
      · obtain ⟨e, he⟩ := hmem
        have hd_inj : Function.Injective d_idx := fun j₁ j₂ h =>
          Fin.ext (Nat.succ.inj (congrArg Fin.val h))
        let emb_d : Fin m ↪ Fin (s + 1) := ⟨d_idx, hd_inj⟩
        have hemb : e.mapDomain d_idx = Finsupp.embDomain emb_d e :=
          (Finsupp.embDomain_eq_mapDomain emb_d e).symm
        have hren_eq : ∀ G : MvPowerSeries (Fin m) B,
            MvPowerSeries.coeff d (MvPowerSeries.rename d_idx G) = MvPowerSeries.coeff e G := by
          intro G
          rw [← he, hemb]
          exact MvPowerSeries.coeff_embDomain_rename emb_d G e
        obtain ⟨N_d, htail, heq⟩ := hExp_m_spec u hu0 γ₁ e
        refine ⟨N_d, fun k hk => by rw [hren_eq, htail k hk], by simp_rw [hren_eq]; exact heq⟩
      · have hz : ∀ G : MvPowerSeries (Fin m) B,
            MvPowerSeries.coeff d (MvPowerSeries.rename d_idx G) = 0 := fun G =>
          MvPowerSeries.coeff_rename_eq_zero d_idx G hmem
        refine ⟨0, fun k _ => ?_, ?_⟩
        · rw [hz, TauCeti.NovikovSeries.coeff_zero]
        · rw [hz, TauCeti.NovikovSeries.coeff_zero, Finset.range_zero, Finset.sum_empty]
    choose N_loc hN_loc_tail hN_loc_eq using fun (d : Fin (s + 1) →₀ ℕ) (γ₁ : MY) =>
      hcoeff_ren (Exp_m u) d γ₁
    let N_big : ℕ := max N_rhs (D_J.sup fun d => (hfin (energy γ)).toFinset.sup fun γ₁ => N_loc d γ₁)
    have hN_rhs_le : N_rhs ≤ N_big := le_max_left _ _
    have hN_loc_le : ∀ d ∈ D_J, ∀ γ₁ ∈ (hfin (energy γ)).toFinset, N_loc d γ₁ ≤ N_big := by
      intro d hd γ₁ hγ₁
      exact le_trans (Finset.le_sup (f := fun γ₁ => N_loc d γ₁) hγ₁)
        (le_trans (Finset.le_sup (f := fun d => (hfin (energy γ)).toFinset.sup fun γ₁ => N_loc d γ₁) hd)
          (le_max_right _ _))
    have hrhs_big : (MvPowerSeries.coeff J (Exp (substHom (MvPowerSeries.rename d_idx u)))).coeff γ =
        ∑ k ∈ Finset.range N_big,
          (MvPowerSeries.coeff J ((substHom (MvPowerSeries.rename d_idx u)) ^ k)).coeff γ *
            ((Nat.factorial k : K)⁻¹) := by
      rw [hN_rhs_eq]
      refine Finset.sum_subset (Finset.range_mono hN_rhs_le) ?_
      intro k hk hnot
      rw [Finset.mem_range, not_lt] at hnot
      rw [hN_rhs_tail k hnot, zero_mul]
    rw [hrhs_big, hlin (MvPowerSeries.rename d_idx (Exp_m u))]
    have hlhs_expand :
        (∑ d ∈ D_J, ∑ γ₁ ∈ (hfin (energy γ)).toFinset,
          (MvPowerSeries.coeff d (MvPowerSeries.rename d_idx (Exp_m u))).coeff γ₁ * w d γ₁) =
        ∑ d ∈ D_J, ∑ γ₁ ∈ (hfin (energy γ)).toFinset,
          (∑ k ∈ Finset.range N_big,
            (MvPowerSeries.coeff d (MvPowerSeries.rename d_idx (u ^ k))).coeff γ₁ *
              ((Nat.factorial k : K)⁻¹)) * w d γ₁ := by
      apply Finset.sum_congr rfl; intro d hd
      apply Finset.sum_congr rfl; intro γ₁ hγ₁
      congr 1
      rw [hN_loc_eq d γ₁]
      refine Finset.sum_subset (Finset.range_mono (hN_loc_le d hd γ₁ hγ₁)) ?_
      intro k _ hnot
      rw [Finset.mem_range, not_lt] at hnot
      rw [hN_loc_tail d γ₁ k hnot, zero_mul]
    rw [hlhs_expand]
    calc ∑ d ∈ D_J, ∑ γ₁ ∈ (hfin (energy γ)).toFinset,
          (∑ k ∈ Finset.range N_big,
            (MvPowerSeries.coeff d (MvPowerSeries.rename d_idx (u ^ k))).coeff γ₁ *
              ((Nat.factorial k : K)⁻¹)) * w d γ₁
        = ∑ d ∈ D_J, ∑ γ₁ ∈ (hfin (energy γ)).toFinset, ∑ k ∈ Finset.range N_big,
            ((MvPowerSeries.coeff d (MvPowerSeries.rename d_idx (u ^ k))).coeff γ₁ * w d γ₁) *
              ((Nat.factorial k : K)⁻¹) := by
          apply Finset.sum_congr rfl; intro d _
          apply Finset.sum_congr rfl; intro γ₁ _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro k _; ring
      _ = ∑ k ∈ Finset.range N_big,
            (∑ d ∈ D_J, ∑ γ₁ ∈ (hfin (energy γ)).toFinset,
              (MvPowerSeries.coeff d (MvPowerSeries.rename d_idx (u ^ k))).coeff γ₁ * w d γ₁) *
              ((Nat.factorial k : K)⁻¹) := by
          conv_lhs =>
            arg 2; ext d
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro k _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro d _
          rw [Finset.sum_mul]
      _ = ∑ k ∈ Finset.range N_big,
            (MvPowerSeries.coeff J ((substHom (MvPowerSeries.rename d_idx u)) ^ k)).coeff γ *
              ((Nat.factorial k : K)⁻¹) := by
          apply Finset.sum_congr rfl; intro k _
          rw [← hlin (MvPowerSeries.rename d_idx (u ^ k)), map_pow, map_pow]
  -- 6. Final finsum formula
  refine ⟨ψ, hψ_inj, hψ_inj.comp (Subring.inclusion_injective hRY_le), ?_⟩
  intro f p hp β₀ J P divArg a₀ divExp term
  have hp_eq : ∀ β, (toPolyRing f).coeff β = p β := htoPoly_coeff f p hp
  have hterm_zero : ∀ β : MY, energy β₀ < energy β →
      (MvPowerSeries.coeff J (term β)).coeff β₀ = 0 := by
    intro β hlt
    dsimp only [term]
    rw [MvPowerSeries.coeff_C_mul]
    exact hsingle_mul_zero β β₀ _ hlt
  have hterm_fin : {β : MY | (MvPowerSeries.coeff J (term β)).coeff β₀ ≠ 0}.Finite := by
    refine (hfin (energy β₀)).subset ?_
    intro β hβ
    by_contra hlt
    exact hβ (hterm_zero β (not_le.mp hlt))
  refine ⟨hterm_fin, ?_⟩
  -- Define the recentered summands `P_rec β` and `D_rec β` matching `recentered_pullback_complex_pairings`
  have hu_vanish' : ∀ β : MY,
      TauCeti.NovikovSeries.coeff (MvPowerSeries.coeff (0 : Fin m →₀ ℕ)
        (∑ j : Fin m, (MvPowerSeries.C (d₀ j - coeffB (a_div j)) + MvPowerSeries.X j) *
          MvPowerSeries.C (coeffB (pairing j β)))) 0 = 0 := by
    intro β
    simpa only [u, hcB] using hu_vanish β
  let u_m (β : MY) : MvPowerSeries (Fin m) B :=
    ∑ j : Fin m,
      (MvPowerSeries.C (d₀ j - coeffB (a_div j)) + MvPowerSeries.X j) *
        MvPowerSeries.C (coeffB (pairing j β))
  let F_m (β : MY) : MvPowerSeries (Fin m) B :=
    MvPowerSeries.C (coeffB (Complex.exp (a₀ β))) * Exp_m (u_m β)
  let P_rec (β : MY) : MvPowerSeries (IY ⊕ Fin m) B :=
    ∑ q ∈ ((toPolyRing f).coeff β).support,
      MvPowerSeries.C (coeffB (((toPolyRing f).coeff β).coeff q)) *
        ∏ i, (MvPowerSeries.C (x₀ i) + MvPowerSeries.X (Sum.inl i)) ^ q i
  let D_rec (β : MY) : MvPowerSeries (IY ⊕ Fin m) B := fun m' =>
    if ∀ i : IY, m' (Sum.inl i) = 0 then
      MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp m').2 (F_m β)
    else 0
  have hD_rec_eq : ∀ β : MY, D_rec β = MvPowerSeries.rename Sum.inr (F_m β) := by
    intro β
    apply MvPowerSeries.ext
    intro m'
    by_cases hm : ∀ i : IY, m' (Sum.inl i) = 0
    · have hm' : m' = Finsupp.embDomain (Function.Embedding.inr : Fin m ↪ IY ⊕ Fin m)
          (Finsupp.sumFinsuppEquivProdFinsupp m').2 := by
        ext t
        cases t with
        | inl i => simp [hm i]
        | inr j =>
          rw [show (Sum.inr j : IY ⊕ Fin m) = (Function.Embedding.inr : Fin m ↪ IY ⊕ Fin m) j from rfl,
            Finsupp.embDomain_apply_self, Finsupp.snd_sumFinsuppEquivProdFinsupp]
          rfl
      change (if ∀ i : IY, m' (Sum.inl i) = 0 then _ else _) = _
      rw [ite_eq_left hm]
      conv_rhs => rw [hm']
      exact (MvPowerSeries.coeff_embDomain_rename _ _ _).symm
    · change (if ∀ i : IY, m' (Sum.inl i) = 0 then _ else _) = _
      rw [ite_eq_right hm]
      symm
      apply MvPowerSeries.coeff_rename_eq_zero
      rintro ⟨x, hx⟩
      apply hm
      intro i
      rw [← hx]
      exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨t, ht⟩; cases ht)
  let G_rec (β : MY) : MvPowerSeries (Fin (s + 1)) B :=
    ren (MvPowerSeries.C (TauCeti.NovikovSeries.single β 1) * (P_rec β * D_rec β))
  have hsubst_C : ∀ b : B, substHom (MvPowerSeries.C b) = MvPowerSeries.C b :=
    fun b => AlgHom.commutes substHom b
  have hsubst_X : ∀ a : Fin (s + 1), substHom (MvPowerSeries.X a) = η a :=
    fun a => MvPowerSeries.substAlgHom_X hsubst a
  have hren_C : ∀ b : B, ren (MvPowerSeries.C b) = MvPowerSeries.C b :=
    fun b => AlgHom.commutes ren.toAlgHom b
  have hren_X : ∀ a : IY ⊕ Fin m, ren (MvPowerSeries.X a) = MvPowerSeries.X (e_base a) :=
    fun a => MvPowerSeries.rename_X e_base a
  have hsubst_G : ∀ β : MY, substHom (G_rec β) = term β := by
    intro β
    have hP_sub : substHom (ren (P_rec β)) = P β := by
      dsimp only [P_rec, P]
      rw [hp_eq β, MvPolynomial.eval₂_eq']
      simp only [map_sum, map_mul, map_prod, map_pow, map_add, hren_C, hsubst_C, hren_X, hsubst_X,
        he_base_inl]
      apply Finset.sum_congr rfl
      intro q _
      congr 1
      apply Finset.prod_congr rfl
      intro v _
      congr 1
      dsimp only [η, x₀]
      ring
    have hu_sub : substHom (MvPowerSeries.rename d_idx (u_m β)) =
        divArg β - MvPowerSeries.C (coeffB (a₀ β)) := by
      dsimp only [u_m, divArg, a₀]
      simp only [map_sum, map_mul, map_add, MvPowerSeries.rename_C, hsubst_C,
        MvPowerSeries.rename_X, hsubst_X]
      rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [η, d₀]
      have hC_sub : (MvPowerSeries.C (MvPowerSeries.constantCoeff (τS (d_idx j)) - coeffB (a_div j)) : S) =
          MvPowerSeries.C (MvPowerSeries.constantCoeff (τS (d_idx j))) - MvPowerSeries.C (coeffB (a_div j)) := by
        rw [eq_sub_iff_add_eq, ← map_add]
        congr 1
        ring
      rw [hC_sub]
      ring
    have hu'_vanish : TauCeti.NovikovSeries.coeff (MvPowerSeries.coeff (0 : V →₀ ℕ)
        (divArg β - MvPowerSeries.C (coeffB (a₀ β)))) 0 = 0 := by
      dsimp only [divArg, a₀]
      simp only [map_sub, map_sum, MvPowerSeries.coeff_zero_C,
        TauCeti.NovikovSeries.coeff_sub, TauCeti.NovikovSeries.coeff_sum]
      have hcoeffB_zero : ∀ z : ℂ, (coeffB z).coeff 0 = algebraMap ℂ K z := by
        intro z
        dsimp only [coeffB, RingHom.comp_apply]
        rw [TauCeti.NovikovSeries.algebraMap_apply, TauCeti.NovikovSeries.coeff_single_same]
        rfl
      have hterm_c : ∀ j : Fin m,
          (MvPowerSeries.coeff (0 : V →₀ ℕ)
            (τS (d_idx j) * MvPowerSeries.C (coeffB (pairing j β)))).coeff 0 =
            algebraMap ℂ K (a_div j * pairing j β) := by
        intro j
        rw [MvPowerSeries.coeff_zero_eq_constantCoeff, map_mul, MvPowerSeries.constantCoeff_C,
          ← MvPowerSeries.coeff_zero_eq_constantCoeff]
        rw [hmul_coeff_eq (R := K)]
        have h0_eq : (hfin (energy (0 : MY))).toFinset = {0} := by
          ext x
          rw [(hfin _).mem_toFinset, Finset.mem_singleton]
          constructor
          · intro hx
            have hle : energy x ≤ 0 := by simpa [map_zero] using hx
            by_contra hne
            linarith [hpos x hne]
          · rintro rfl; exact Set.mem_ofPred.mpr le_rfl
        rw [h0_eq, Finset.singleton_product_singleton, Finset.sum_singleton, add_zero,
          ite_eq_left rfl, hcoeffB_zero, map_mul]
        congr 1
        exact ha_div j
      have h0_a₀ : ∀ j : Fin m, (coeffB (a_div j * pairing j β)).coeff 0 =
          algebraMap ℂ K (a_div j * pairing j β) := fun j => hcoeffB_zero _
      simp_rw [hterm_c, h0_a₀]
      exact sub_self _
    have hD_sub : substHom (ren (D_rec β)) = divExp β := by
      rw [hD_rec_eq β]
      have hren_comp : ren (MvPowerSeries.rename Sum.inr (F_m β)) =
          MvPowerSeries.rename d_idx (F_m β) := by
        change ((MvPowerSeries.rename e_base).comp (MvPowerSeries.rename Sum.inr)) (F_m β) = _
        have hfun : (e_base : IY ⊕ Fin m → Fin (s + 1)) ∘ Sum.inr = d_idx :=
          funext he_base_inr
        simpa only [hfun] using congrFun (congrArg DFunLike.coe
          (MvPowerSeries.rename_comp_rename (R := B) (f := Sum.inr) (g := e_base))) (F_m β)
      rw [hren_comp]
      dsimp only [F_m, divExp]
      rw [map_mul, map_mul, MvPowerSeries.rename_C, hsubst_C]
      congr 1
      rw [hsubst_exp (u_m β) (hu_vanish' β) (by rw [hu_sub]; exact hu'_vanish), hu_sub]
    dsimp only [G_rec, term]
    rw [map_mul, map_mul, map_mul, map_mul, hren_C, hsubst_C, hP_sub, hD_sub]
  -- Apply `hsubst_lin` to `ψ f = substHom (ren (Ψ_rec (toPolyRing f)))`
  obtain ⟨D_J, w, hlin⟩ := hsubst_lin J β₀
  have hG_coeff_eq : ∀ (d : Fin (s + 1) →₀ ℕ) (γ₁ : MY),
      γ₁ ∈ (hfin (energy β₀)).toFinset →
      (MvPowerSeries.coeff d (ren (Ψ_rec (toPolyRing f)))).coeff γ₁ =
        ∑ β ∈ (hfin (energy β₀)).toFinset, (MvPowerSeries.coeff d (G_rec β)).coeff γ₁ := by
    intro d γ₁ hγ₁
    have hγ₁_le : energy γ₁ ≤ energy β₀ := (hfin _).mem_toFinset.mp hγ₁
    let d' : (IY ⊕ Fin m) →₀ ℕ := d.equivMapDomain e_base.symm
    have hd_ren : ∀ H : MvPowerSeries (IY ⊕ Fin m) B,
        MvPowerSeries.coeff d (ren H) = MvPowerSeries.coeff d' H := by
      intro H
      have hd_eq : d = Finsupp.embDomain e_base.toEmbedding d' := by
        ext a
        conv_rhs => rw [← e_base.apply_symm_apply a]
        change d a = (Finsupp.embDomain e_base.toEmbedding d') (e_base.toEmbedding (e_base.symm a))
        rw [Finsupp.embDomain_apply_self]
        simp [d', Finsupp.equivMapDomain_apply]
      conv_lhs => rw [hd_eq]
      exact MvPowerSeries.coeff_embDomain_rename e_base.toEmbedding H d'
    rw [hd_ren]
    have hrec := hΨ_rec_eq (toPolyRing f) γ₁ d'
    simp only [u, hcB] at hrec
    rw [hrec]
    simp_rw [G_rec, hd_ren]
    refine Finset.sum_subset ?_ ?_
    · intro β hβ
      exact (hfin _).mem_toFinset.mpr (((hfin _).mem_toFinset.mp hβ).trans hγ₁_le)
    · intro β _ hnot
      have hlt : energy γ₁ < energy β := not_le.mp (fun h => hnot ((hfin _).mem_toFinset.mpr h))
      rw [MvPowerSeries.coeff_C_mul]
      exact hsingle_mul_zero β γ₁ _ hlt
  change (MvPowerSeries.coeff J (substHom (ren (Ψ_rec (toPolyRing f))))).coeff β₀ = _
  rw [hlin]
  calc ∑ d ∈ D_J, ∑ γ₁ ∈ (hfin (energy β₀)).toFinset,
        (MvPowerSeries.coeff d (ren (Ψ_rec (toPolyRing f)))).coeff γ₁ * w d γ₁
      = ∑ d ∈ D_J, ∑ γ₁ ∈ (hfin (energy β₀)).toFinset,
          (∑ β ∈ (hfin (energy β₀)).toFinset, (MvPowerSeries.coeff d (G_rec β)).coeff γ₁) * w d γ₁ := by
        apply Finset.sum_congr rfl; intro d _
        apply Finset.sum_congr rfl; intro γ₁ hγ₁
        rw [hG_coeff_eq d γ₁ hγ₁]
    _ = ∑ β ∈ (hfin (energy β₀)).toFinset,
          ∑ d ∈ D_J, ∑ γ₁ ∈ (hfin (energy β₀)).toFinset,
            (MvPowerSeries.coeff d (G_rec β)).coeff γ₁ * w d γ₁ := by
        simp_rw [Finset.sum_mul]
        conv_lhs =>
          arg 2; ext d
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
    _ = ∑ β ∈ (hfin (energy β₀)).toFinset, (MvPowerSeries.coeff J (term β)).coeff β₀ := by
        apply Finset.sum_congr rfl; intro β _
        rw [← hlin (G_rec β), hsubst_G β]
    _ = ∑ᶠ β : MY, (MvPowerSeries.coeff J (term β)).coeff β₀ := by
        symm
        refine finsum_eq_sum_of_support_subset _ ?_
        intro β hβ
        by_contra hnot
        exact hβ (hterm_zero β (not_le.mp (fun h => hnot ((hfin _).mem_toFinset.mpr h))))

/-- Composing `recentered_pullback_complex_pairings` with `base_submersion_injective` on the
polynomial-coefficient subring `CY_sub` produces an injective ring homomorphism `ψ : CY_sub →+* S`
(whose restriction to any subring `RY_sub ≤ CY_sub` is injective) satisfying the explicit
`finsum` pullback formula in `S = (ℂ((T))[[MY]])[[V]]`. -/
@[blueprint "ROOT.nonempty.general_nonrational.base_map_injective.compose_recentered_and_submersion"]
theorem composeRecenteredAndSubmersion
    {MY : Type} [AddCommMonoid MY]
    (energy : MY →+ ℝ)
    (hpos : ∀ β : MY, β ≠ 0 → 0 < energy β)
    (hfin : ∀ E : ℝ, {β : MY | energy β ≤ E}.Finite)
    (m s : ℕ) (hms : m ≤ s)
    (V : Type) [instV : Fintype V]
    (τS : Fin (s + 1) → MvPowerSeries V (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy))
    (a_div : Fin m → ℂ)
    (ha_div : ∀ j : Fin m,
      (MvPowerSeries.coeff (0 : V →₀ ℕ) (τS ⟨j.1 + 1, by omega⟩)).coeff 0 =
        algebraMap ℂ (LaurentSeries ℂ) (a_div j))
    (hrank : LinearIndependent (LaurentSeries ℂ) (fun i : Fin (s + 1) => fun α : V =>
      (MvPowerSeries.coeff (Finsupp.single α 1) (τS i)).coeff 0))
    (pairing : Fin m → MY →+ ℂ)
    (CY_sub RY_sub : Subring (TauCeti.NovikovSeries
      (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ) MY energy))
    (hCY_mem : ∀ a, a ∈ CY_sub ↔ ∀ β, a.coeff β ∈
      (MvPolynomial.coeToMvPowerSeries.ringHom :
        MvPolynomial (Option {i : Fin (s + 1) // m < i.val}) ℂ →+*
          MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ).range)
    (hRY_le : RY_sub ≤ CY_sub) :
    let IY := Option {i : Fin (s + 1) // m < i.val}
    let K := LaurentSeries ℂ
    let B := TauCeti.NovikovSeries K MY energy
    let coeffB := (algebraMap K B).comp (algebraMap ℂ K)
    let S := MvPowerSeries V B
    let x_idx : IY → Fin (s + 1) := fun
      | none => 0
      | some i => i.1
    let d_idx : Fin m → Fin (s + 1) := fun j => ⟨j.1 + 1, by omega⟩
    ∀ (Exp : S → S),
      (∀ f : S, (MvPowerSeries.coeff 0 f).coeff 0 = 0 →
        ∀ (γ : MY) (J : V →₀ ℕ), ∃ N : ℕ,
          (∀ k, N ≤ k → (MvPowerSeries.coeff J (f ^ k)).coeff γ = 0) ∧
          (MvPowerSeries.coeff J (Exp f)).coeff γ =
            ∑ k ∈ Finset.range N, (MvPowerSeries.coeff J (f ^ k)).coeff γ * (k.factorial : K)⁻¹) →
      ∃ ψ : ↥CY_sub →+* S, Function.Injective ψ ∧
      Function.Injective (ψ.comp (Subring.inclusion hRY_le)) ∧
      ∀ (f : ↥CY_sub) (p : MY → MvPolynomial IY ℂ)
        (_hp : ∀ β, (p β : MvPowerSeries IY ℂ) = f.1.coeff β)
        (β₀ : MY) (J : V →₀ ℕ),
        let P (β : MY) : S :=
          MvPolynomial.eval₂ (MvPowerSeries.C.comp coeffB)
            (fun v => τS (x_idx v)) (p β)
        let divArg (β : MY) : S :=
          ∑ j : Fin m, τS (d_idx j) * MvPowerSeries.C (coeffB (pairing j β))
        let a₀ (β : MY) : ℂ := ∑ j : Fin m, a_div j * pairing j β
        let divExp (β : MY) : S :=
          MvPowerSeries.C (coeffB (Complex.exp (a₀ β))) *
            Exp (divArg β - MvPowerSeries.C (coeffB (a₀ β)))
        let term (β : MY) : S :=
          MvPowerSeries.C (TauCeti.NovikovSeries.single β 1) * (P β * divExp β)
        {β : MY | (MvPowerSeries.coeff J (term β)).coeff β₀ ≠ 0}.Finite ∧
        (MvPowerSeries.coeff J (ψ f)).coeff β₀ =
          ∑ᶠ β : MY, (MvPowerSeries.coeff J (term β)).coeff β₀ :=
  composeRecenteredAndSubmersion_field energy hpos hfin m s hms V τS a_div ha_div hrank pairing
    CY_sub RY_sub hCY_mem hRY_le

end HodgeAtoms
