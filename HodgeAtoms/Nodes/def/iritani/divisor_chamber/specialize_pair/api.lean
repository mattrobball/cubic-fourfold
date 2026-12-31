module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.family_ring
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.family_value
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.exponent_cone
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_data
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_degree
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.gaussian_moments
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.glue.setup
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.variable_change
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.Algebra.Polynomial.Laurent
import all HodgeAtoms.Nodes.«def».iritani.stationary_factorization.variable_change
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.pair_push
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.monomial_kernel
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul.api
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Ring

public noncomputable section

open scoped Classical
open PowerSeries

namespace HodgeAtoms

/-- Set the translation letter to zero and trade each exponential letter
for one unit of inverse degree, preserving the factor pair. -/
theorem divisor_spec_push
    {N_grp B U' H : Type} [AddCommGroup N_grp] [LinearOrder B] [LinearOrder U']
    [Ring H] [Algebra ℂ H]
    (D : AddSubmonoid N_grp)
    (U : Finset B)
    (weight : B → ℤ)
    (s ε : U') (hsε : s ≠ ε) (ι : ↥U ↪o U')
    (hs_not_range : s ∉ Set.range ι) (hε_not_range : ε ∉ Set.range ι)
    (hrange_U' : ∀ a : U', a ∉ Set.range ι → a = s ∨ a = ε)
    (θ' : U' → ℤ) (hθ'_ι : ∀ u : ↥U, θ' (ι u) = weight u.1)
    (hθ'_s : θ' s = 2) (hθ'_ε : θ' ε = 2)
    (hA₀ : ∀ x ∈ glueCone D U, {fs : List ((N_grp × ℤ) × (↥U →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ glueCone D U ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (A' : AddSubmonoid ((N_grp × ℤ) × (U' →₀ ℕ)))
    (hcone : ∀ g, g ∈ A' ↔ g.1.1 ∈ D ∧ (g.2 s : ℤ) + 2 * (g.2 ε : ℤ) ≤ g.1.2)
    (hA' : ∀ x ∈ A', {fs : List ((N_grp × ℤ) × (U' →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ A' ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (ν : N_grp →+ ℤ)
    (wtL : (N_grp × ℤ) →+ ℤ) (hwtL_apply : ∀ l : N_grp × ℤ, wtL l = ν l.1 - 2 * l.2)
    (wt' : ((N_grp × ℤ) × (U' →₀ ℕ)) →+ ℤ)
    (hwt'_apply : ∀ (l : N_grp × ℤ) (m : U' →₀ ℕ),
      wt' (l, m) = wtL l + m.sum (fun a e => (e : ℤ) * θ' a))
    {N_b : ℕ} (b : Module.Basis (Fin N_b) ℂ H) (deg : Fin N_b → ℕ)
    (Hc : ℤ → Submodule ℂ H)
    (S : Fin N_b → ↥D × (Fin N_b →₀ ℕ) → ℕ → H) (wD : ↥D → ℤ)

    (rk' : ((N_grp × ℤ) × (U' →₀ ℕ)) →+ ℤ)
    (hSD' : SolutionData (familyTwist θ' A' hA') Hc wt' rk'
      (novikovSeries θ' A' hA' (fun d : ↥D => (d.val, (0 : ℤ))) (fun _ => 1))
      S b (fun i => (deg i : ℤ)) wD)
    (τ₃ : (N_grp × ℤ) × (U' →₀ ℕ) → H)
    (v₃ : (N_grp × ℤ) × (U' →₀ ℕ) → Polynomial H)
    (hFP₃ : FactorPair (familyTwist θ' A' hA') Hc wt' 1 τ₃ v₃) :
    let θ_U := fun u : ↥U => weight u.1
    let A₀ := glueCone D U
    ∃ τ₄ v₄, FactorPair (familyTwist θ_U A₀ hA₀) Hc (glueWeight ν weight U) 1 τ₄ v₄ ∧
      ∀ (d : ↥D) (n : ℤ) (m : ↥U →₀ ℕ), 0 ≤ n → (∀ u, Odd (θ_U u) → m u ≤ 1) → ∀ p,
        familyValue (familyTwist θ_U A₀ hA₀)
          (novikovSeries θ_U A₀ hA₀ (fun d : ↥D => (d.val, (0 : ℤ))) (fun _ => 1))
          S b τ₄ v₄ ((d.val,n),m) p =
          ∑ j ∈ Finset.range (n.toNat+1),
            familyValue (familyTwist θ' A' hA')
              (novikovSeries θ' A' hA' (fun d : ↥D => (d.val, (0 : ℤ))) (fun _ => 1))
              S b τ₃ v₃ ((d.val,n+j),m.embDomain ι.toEmbedding + Finsupp.single ε j) p := by
  intro θ_U A₀
  let E_χ' := novikovSeries θ' A' hA' (fun d : ↥D => (d.val, (0 : ℤ))) (fun _ => 1)
  let E_χ := novikovSeries θ_U A₀ hA₀ (fun d : ↥D => (d.val, (0 : ℤ))) (fun _ => 1)
  have hs_even : ¬ Odd (θ' s) := by rw [hθ'_s]; decide
  have hε_even : ¬ Odd (θ' ε) := by rw [hθ'_ε]; decide
  have heven_not_range : ∀ a : U', a ∉ Set.range ι → ¬ Odd (θ' a) := fun a ha => by
    rcases hrange_U' a ha with rfl | rfl
    · exact hs_even
    · exact hε_even
  let Φ_spec := specializeKernel (hA := hA₀) ι θ_U θ' hθ'_ι heven_not_range s ε hrange_U'
    hε_not_range (0, -1) 1 A' hA'
    (fun l m hm ms => by
      obtain ⟨h1,h2⟩ := (hcone _).mp hm
      rw [glueCone_mem]
      refine ⟨by simpa using h1, ?_⟩
      change 0 ≤ l.2 + (m ε : ℕ) • (-1 : ℤ)
      change (m s : ℤ) + 2 * (m ε : ℤ) ≤ l.2 at h2
      simp only [nsmul_eq_mul,mul_neg_one]
      omega)
    (fun g => g.1.2.toNat)
    (fun l m hm _ => by
      have h2 := ((hcone _).mp hm).2
      change (m s : ℤ) + 2 * (m ε : ℤ) ≤ l.2 at h2
      change m ε ≤ (l.2 + (m ε : ℕ) • (-1 : ℤ)).toNat
      simp only [nsmul_eq_mul,mul_neg_one]
      omega)
  have hwt_spec : ∀ p q, p ∈ (familyTwist θ' A' hA').K → Φ_spec.ker p q ≠ 0 →
      wt' p = glueWeight ν weight U q := by
    intro p q _ hne
    rw [specializeKernel_ker] at hne
    have hq : (p.1 + p.2 ε • (0, -1), restrictBulk ι p.2) = q := by
      by_contra h; exact hne (ite_eq_right h)
    rw [ite_eq_left hq] at hne
    have hs0 : p.2 s = 0 := by
      by_contra h; exact hne (by rw [zero_pow h, zero_mul])
    rw [← hq, hwt'_apply, hwtL_apply, glueWeight_apply]
    have hsum : p.2.sum (fun a n => (n : ℤ) * θ' a) =
        (restrictBulk ι p.2).sum (fun u n => (n : ℤ) * weight u.1) + 2 * (p.2 ε : ℤ) := by
      have hsplit : p.2 = (restrictBulk ι p.2).embDomain ι.toEmbedding + Finsupp.single ε (p.2 ε) := by
        refine Finsupp.ext fun a => ?_
        rw [Finsupp.add_apply]
        by_cases ha : a ∈ Set.range ι
        · obtain ⟨u, rfl⟩ := ha
          rw [Finsupp.single_eq_of_ne (fun h => hε_not_range ⟨u, h⟩), add_zero]
          exact ((Finsupp.embDomain_apply_self ι.toEmbedding _ u).trans
            (restrictBulk_apply ι p.2 u)).symm
        · rw [Finsupp.embDomain_of_notMem_range _ _ _ ha, zero_add]
          rcases hrange_U' a ha with rfl | rfl
          · rw [Finsupp.single_eq_of_ne hsε, hs0]
          · rw [Finsupp.single_eq_same]
      conv_lhs => rw [hsplit]
      rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring),
        Finsupp.embDomain_eq_mapDomain, Finsupp.sum_mapDomain_index_inj ι.toEmbedding.injective,
        Finsupp.sum_single_index (by simp), hθ'_ε]
      have hcongr : (restrictBulk ι p.2).sum (fun u n => (n : ℤ) * θ' (ι u)) =
          (restrictBulk ι p.2).sum (fun u n => (n : ℤ) * weight u.1) :=
        Finsupp.sum_congr fun u _ => by rw [hθ'_ι u]
      rw [show (restrictBulk ι p.2).sum (fun a b => (b : ℤ) * θ' (ι.toEmbedding a)) =
          (restrictBulk ι p.2).sum (fun u n => (n : ℤ) * weight u.1) from hcongr]
      ring
    rw [hsum]
    dsimp only
    rw [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero,
      nsmul_eq_mul, mul_neg_one]
    ring
  have hzero_spec : ∀ p, p ∈ (familyTwist θ' A' hA').K → Φ_spec.ker p 0 ≠ 0 → p = 0 := by
    intro p hp hne
    rw [specializeKernel_ker] at hne
    have hq : (p.1 + p.2 ε • (0, -1), restrictBulk ι p.2) = 0 := by
      by_contra h; exact hne (ite_eq_right h)
    rw [ite_eq_left hq] at hne
    have hs0 : p.2 s = 0 := by
      by_contra h; exact hne (by rw [zero_pow h, zero_mul])
    have hp1_1 : p.1.1 = 0 := by
      have := congrArg (fun x : (N_grp × ℤ) × (↥U →₀ ℕ) => x.1.1) hq
      simpa using this
    have hp1_2 : p.1.2 + -(p.2 ε : ℤ) = 0 := by
      have := congrArg (fun x : (N_grp × ℤ) × (↥U →₀ ℕ) => x.1.2) hq
      simpa using this
    have hrb0 : restrictBulk ι p.2 = 0 := congrArg Prod.snd hq
    have hle := ((hcone p).mp ((familyTwist_mem_K θ' A' hA' p).mp hp)).2
    have hε0 : p.2 ε = 0 := by omega
    refine Prod.ext (Prod.ext hp1_1 (by change p.1.2 = 0; omega)) (Finsupp.ext fun a => ?_)
    by_cases ha : a ∈ Set.range ι
    · obtain ⟨u, rfl⟩ := ha
      exact (restrictBulk_apply ι p.2 u).symm.trans (DFunLike.congr_fun hrb0 u)
    · rcases hrange_U' a ha with rfl | rfl
      · exact hs0
      · exact hε0
  have hE_spec : ∀ d : ↥D, Φ_spec.hom (E_χ' d) = E_χ d := by
    intro d
    refine TwistSeries.ext_of_mem fun q hqK hqg => ?_
    rw [Φ_spec.hom_coeff (E_χ' d) ⟨hqK, hqg⟩]
    dsimp only [E_χ]
    rw [novikovSeries_def, familySeries_coeff, ite_eq_left ⟨hqK, hqg⟩]
    by_cases hq : q = ((d.val, 0), 0)
    · subst hq
      rw [ite_eq_left rfl]
      have h0mem : ((d.val, (0 : ℤ)), (0 : U' →₀ ℕ)) ∈ Φ_spec.src ((d.val, 0), 0) :=
        Φ_spec.mem_src ((d.val, 0), 0) ((d.val, 0), 0)
          ((familyTwist_mem_K θ' A' hA' _).mpr ((hcone _).mpr ⟨d.2, by simp⟩))
          ((familyTwist_good θ' A' hA' _).mpr fun _ _ => Nat.zero_le _)
          hqK hqg (by
            rw [specializeKernel_ker]
            have h1 : (((d.val, (0 : ℤ)) + (0 : U' →₀ ℕ) ε • (0, -1), restrictBulk ι (0 : U' →₀ ℕ)) :
                (N_grp × ℤ) × (↥U →₀ ℕ)) = ((d.val, 0), 0) := by simp [map_zero]
            rw [ite_eq_left h1]
            simp)
      rw [Finset.sum_eq_single ((d.val, (0 : ℤ)), (0 : U' →₀ ℕ))]
      · dsimp only [E_χ']
        rw [specializeKernel_ker, novikovSeries_def, familySeries_coeff]
        have h1 : (((d.val, (0 : ℤ)) + (0 : U' →₀ ℕ) ε • (0, -1), restrictBulk ι (0 : U' →₀ ℕ)) :
            (N_grp × ℤ) × (↥U →₀ ℕ)) = ((d.val, 0), 0) := by
          simp [map_zero]
        have h0Kg : ((d.val, (0 : ℤ)), (0 : U' →₀ ℕ)) ∈ (familyTwist θ' A' hA').K ∧
            (familyTwist θ' A' hA').good ((d.val, 0), 0) :=
          ⟨(familyTwist_mem_K θ' A' hA' _).mpr ((hcone _).mpr ⟨d.2, by simp⟩),
            (familyTwist_good θ' A' hA' _).mpr fun _ _ => Nat.zero_le _⟩
        rw [ite_eq_left h1, ite_eq_left h0Kg, ite_eq_left rfl]
        simp
      · intro p _ hp
        have hz : (E_χ' d).coeff p = 0 := by
          by_contra hne
          exact hp (novikovSeries_coeff_ne_zero θ' A' hA' _ (fun _ => 1) d p hne)
        rw [hz, mul_zero]
      · exact fun h => absurd h0mem h
    · rw [ite_eq_right hq]
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases hp : p = ((d.val, 0), 0)
      · subst hp
        rw [specializeKernel_ker]
        have hne : (((d.val, (0 : ℤ)) + (0 : U' →₀ ℕ) ε • (0, -1), restrictBulk ι (0 : U' →₀ ℕ)) :
            (N_grp × ℤ) × (↥U →₀ ℕ)) ≠ q := by
          simpa [map_zero] using Ne.symm hq
        rw [ite_eq_right hne, zero_mul]
      · have hz : (E_χ' d).coeff p = 0 := by
          by_contra hne
          exact hp (novikovSeries_coeff_ne_zero θ' A' hA' _ (fun _ => 1) d p hne)
        rw [hz, mul_zero]
  obtain ⟨τ₄, v₄, hFP₄, hMV₄_raw⟩ := FactorPair.push hSD' Φ_spec hwt_spec hzero_spec hE_spec hFP₃
  refine ⟨τ₄,v₄,hFP₄,fun d n m hn_nonneg hmgood p => ?_⟩
  have hqK : ((d.val, n), m) ∈ A₀ := (glueCone_mem D U _).mpr ⟨d.2, hn_nonneg⟩
  rw [hMV₄_raw ((d.val, n), m) ((familyTwist_mem_K θ_U A₀ hA₀ _).mpr hqK)
    ((familyTwist_good θ_U A₀ hA₀ _).mpr hmgood) p]
  let embSpec : ℕ → (N_grp × ℤ) × (U' →₀ ℕ) := fun b_idx =>
    ((d.val, n + b_idx), m.embDomain ι.toEmbedding + Finsupp.single ε b_idx)
  have hinjSpec : Function.Injective embSpec := by
    intro b₁ b₂ h
    have h2 := congrArg (fun x : (N_grp × ℤ) × (U' →₀ ℕ) => x.2 ε) h
    dsimp only [embSpec] at h2
    rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.embDomain_of_notMem_range _ _ _ hε_not_range,
      Finsupp.single_eq_same, Finsupp.single_eq_same, zero_add, zero_add] at h2
    exact h2
  have hsrc : Φ_spec.src ((d.val,n),m) = (Finset.range (n.toNat+1)).image embSpec := by
    unfold Φ_spec specializeKernel
    rw [TwistKernel.monomial_src]
    ext p
    simp only [Finset.mem_image,embSpec,Prod.mk_sub_mk,Prod.smul_mk,smul_zero,
      sub_zero,nsmul_eq_mul,mul_neg_one,sub_neg_eq_add]
  rw [hsrc,Finset.sum_image hinjSpec.injOn]
  apply Finset.sum_congr rfl
  intro b_idx _
  have hbs : (embSpec b_idx).2 s = 0 := by
    dsimp only [embSpec]
    rw [Finsupp.add_apply, Finsupp.embDomain_of_notMem_range _ _ _ hs_not_range,
      Finsupp.single_eq_of_ne hsε, add_zero]
  have hbε : (embSpec b_idx).2 ε = b_idx := by
    dsimp only [embSpec]
    rw [Finsupp.add_apply, Finsupp.embDomain_of_notMem_range _ _ _ hε_not_range,
      Finsupp.single_eq_same, zero_add]
  have hrb : restrictBulk ι (embSpec b_idx).2 = m := by
    dsimp only [embSpec]
    rw [map_add, restrictBulk_embDomain, restrictBulk_single_of_notMem ι ε hε_not_range,
      add_zero]
  have heq : ((embSpec b_idx).1 + b_idx • (0, -1),m) = ((d.val,n),m) := by
    simp [embSpec]
  rw [specializeKernel_ker,hbs,hbε,hrb,ite_eq_left heq,pow_zero,one_pow,one_mul,one_smul]
end HodgeAtoms
