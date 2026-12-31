module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.fibre_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.fibre_substitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.fibre_pushforward_public.fibreFiniteSubring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.fibre_substitution_public.substCoeff

@[expose] public section

open Finset TauCeti

namespace HodgeAtoms.SourceMapInjective

variable {H G X : Type*} [AddCommMonoid H] [AddCommMonoid G] [DecidableEq X] {m : ℕ}
variable {eH : H →+ ℝ} {eG : G →+ ℝ}

local notation "splitIdx" => Finsupp.sumFinsuppAddEquivProdFinsupp

/-- On a subring of series whose bulk coefficients have finite fibres, the substitution takes
values in power series over the series with finite fibres. -/
theorem exists_substLift (N : ℕ) (d : H →+ ℤ) (ℓ : Fin m → H →+ ℚ) (p : H →+ G)
    (hanti : ∀ α : G, {q : G × G | q.1 + q.2 = α}.Finite)
    (R : Subring (NovikovSeries (MvPowerSeries X ℂ) H eH))
    (hR : ∀ a ∈ R, ∀ (α : G) (u : X →₀ ℕ),
      {β | p β = α ∧ MvPowerSeries.coeff u (a.coeff β) ≠ 0}.Finite) :
    ∃ ρ : R →+* MvPowerSeries (X ⊕ Fin m)
        (fibreFiniteSubring (K := LaurentSeries ℂ) (eH := eH) p hanti),
      ∀ (a : R) (n : X ⊕ Fin m →₀ ℕ),
        (MvPowerSeries.coeff n (ρ a)).1 =
          substCoeff N d ℓ a.1 (splitIdx n).1 (splitIdx n).2 := by
  classical
  let F := fibreFiniteSubring (K := LaurentSeries ℂ) (eH := eH) p hanti
  have hmem : ∀ (a : R) (u : X →₀ ℕ) (v : Fin m →₀ ℕ), substCoeff N d ℓ a.1 u v ∈ F :=
    fun a u v α => (hR a.1 a.2 α u).subset fun β hβ =>
      ⟨hβ.1, coeff_ne_zero_of_substCoeff hβ.2⟩
  let toF : R → MvPowerSeries (X ⊕ Fin m) F := fun a n =>
    ⟨substCoeff N d ℓ a.1 (splitIdx n).1 (splitIdx n).2, hmem a _ _⟩
  let j : MvPowerSeries (X ⊕ Fin m) F →+*
      MvPowerSeries (X ⊕ Fin m) (NovikovSeries (LaurentSeries ℂ) H eH) :=
    MvPowerSeries.map F.subtype
  have hj : Function.Injective j := by
    intro x y h
    refine MvPowerSeries.ext fun n => Subtype.ext ?_
    simpa [j] using congrArg (MvPowerSeries.coeff n) h
  have hjF : ∀ a, j (toF a) = substHom N d ℓ a.1 := fun a => by
    refine MvPowerSeries.ext fun n => ?_
    simp only [j, MvPowerSeries.coeff_map]
    rfl
  refine ⟨{ toFun := toF
            map_one' := hj (by rw [hjF, map_one, Subring.coe_one, map_one])
            map_mul' := fun a b => hj (by
              rw [map_mul, hjF, hjF, hjF, Subring.coe_mul, map_mul])
            map_zero' := hj (by rw [hjF, map_zero, Subring.coe_zero, map_zero])
            map_add' := fun a b => hj (by
              rw [map_add, hjF, hjF, hjF, Subring.coe_add, map_add]) },
    fun a n => rfl⟩

/-- The abstract source substitution. Let `p : H → G` and `d : H → ℤ` be additive maps which
together separate the classes of `H`, where every element of `G` has finitely many decompositions
and sets of bounded energy in `G` are finite. On a subring of Novikov series whose bulk
coefficients have finite fibres over `G`, pushing forward along `p`, recording `d` as a Laurent
exponent and restoring the divisor exponentials is an injective ring homomorphism. -/
theorem exists_fibre_substitution (N : ℕ) (hN : 0 < N) (d : H →+ ℤ) (ℓ : Fin m → H →+ ℚ)
    (p : H →+ G) (hinj : Function.Injective fun β => (p β, d β))
    (hanti : ∀ α : G, {q : G × G | q.1 + q.2 = α}.Finite)
    (hG : ∀ C : ℝ, {α : G | eG α < C}.Finite)
    (R : Subring (NovikovSeries (MvPowerSeries X ℂ) H eH))
    (hR : ∀ a ∈ R, ∀ (α : G) (u : X →₀ ℕ),
      {β | p β = α ∧ MvPowerSeries.coeff u (a.coeff β) ≠ 0}.Finite) :
    ∃ ψ : R →+* MvPowerSeries (X ⊕ Fin m) (NovikovSeries (LaurentSeries ℂ) G eG),
      Function.Injective ψ ∧
        ∀ (a : R) (α : G) (u : X →₀ ℕ) (v : Fin m →₀ ℕ),
          (MvPowerSeries.coeff
            (u.embDomain Function.Embedding.inl + v.embDomain Function.Embedding.inr)
            (ψ a)).coeff α =
          ∑ᶠ β ∈ {β | p β = α ∧ MvPowerSeries.coeff u (a.1.coeff β) ≠ 0},
            HahnSeries.single ((N : ℤ) * d β)
              (MvPowerSeries.coeff u (a.1.coeff β) *
                ∏ i, ((ℓ i β : ℚ) : ℂ) ^ v i / ((v i).factorial : ℂ)) := by
  classical
  obtain ⟨ρ, hρ⟩ := exists_substLift (eH := eH) N d ℓ p hanti R hR
  let ψ : R →+* MvPowerSeries (X ⊕ Fin m) (NovikovSeries (LaurentSeries ℂ) G eG) :=
    (MvPowerSeries.map (fibrePush p hanti hG)).comp ρ
  have hform : ∀ (a : R) (α : G) (u : X →₀ ℕ) (v : Fin m →₀ ℕ),
      (MvPowerSeries.coeff
        (u.embDomain Function.Embedding.inl + v.embDomain Function.Embedding.inr)
        (ψ a)).coeff α =
      ∑ᶠ β ∈ {β | p β = α ∧ MvPowerSeries.coeff u (a.1.coeff β) ≠ 0},
        HahnSeries.single ((N : ℤ) * d β)
          (MvPowerSeries.coeff u (a.1.coeff β) *
            ∏ i, ((ℓ i β : ℚ) : ℂ) ^ v i / ((v i).factorial : ℂ)) := by
    intro a α u v
    set n := u.embDomain Function.Embedding.inl + v.embDomain Function.Embedding.inr with hn
    have hsplit : splitIdx n = (u, v) := by
      refine Prod.ext (Finsupp.ext fun i => ?_) (Finsupp.ext fun i => ?_)
      · change n (Sum.inl i) = u i
        have h2 : v.embDomain (Function.Embedding.inr (α := X) (β := Fin m)) (Sum.inl i) = 0 :=
          Finsupp.embDomain_of_notMem_range _ _ _ (by simp)
        simp [hn, h2]
      · change n (Sum.inr i) = v i
        have h2 : u.embDomain (Function.Embedding.inl (α := X) (β := Fin m)) (Sum.inr i) = 0 :=
          Finsupp.embDomain_of_notMem_range _ _ _ (by simp)
        simp [hn, h2]
    have hcoeff : (MvPowerSeries.coeff n (ψ a)).coeff α =
        fibreSum p (substCoeff N d ℓ a.1 u v).coeff α := by
      simp only [ψ, RingHom.comp_apply, MvPowerSeries.coeff_map]
      change fibreSum p (MvPowerSeries.coeff n (ρ a)).1.coeff α = _
      rw [hρ, hsplit]
    have hfin := hR a.1 a.2 α u
    rw [hcoeff, finsum_mem_eq_finite_toFinset_sum _ hfin,
      fibreSum_eq_sum hfin.toFinset (fun β hβ => ((Set.Finite.mem_toFinset _).mp hβ).1)
        (fun β h1 h2 => (Set.Finite.mem_toFinset _).mpr
          ⟨h1, coeff_ne_zero_of_substCoeff h2⟩)]
    refine Finset.sum_congr rfl fun β _ => ?_
    change HahnSeries.single ((N : ℤ) * d β)
      (MvPowerSeries.coeff u (a.1.coeff β) *
        expCoeff (fun i => (algebraMap ℚ ℂ).toAddMonoidHom.comp (ℓ i)) v β) = _
    congr 1
    congr 1
    simp only [expCoeff]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [div_eq_mul_inv]
    have h1 : ((algebraMap ℚ ℂ).toAddMonoidHom.comp (ℓ i)) β = ((ℓ i β : ℚ) : ℂ) := by
      simp
    have h2 : PowerSeries.coeff (v i) (PowerSeries.exp ℂ) = (((v i).factorial : ℕ) : ℂ)⁻¹ := by
      rw [PowerSeries.coeff_exp, one_div, map_inv₀]
      simp
    rw [h1, h2]
  refine ⟨ψ, (injective_iff_map_eq_zero ψ).mpr fun a ha => ?_, hform⟩
  refine Subtype.ext (NovikovSeries.ext fun β => MvPowerSeries.ext fun u => ?_)
  by_contra hne
  have hne' : MvPowerSeries.coeff u (a.1.coeff β) ≠ 0 := by simpa using hne
  have h := hform a (p β) u 0
  rw [ha, map_zero] at h
  have hfin := hR a.1 a.2 (p β) u
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at h
  have hβmem : β ∈ hfin.toFinset := (Set.Finite.mem_toFinset _).mpr ⟨rfl, hne'⟩
  have hcoef := congrArg (fun z : LaurentSeries ℂ => z.coeff ((N : ℤ) * d β)) h
  simp only [HahnSeries.coeff_sum] at hcoef
  rw [Finset.sum_eq_single β ?_ (fun hnot => absurd hβmem hnot),
    HahnSeries.coeff_single_same] at hcoef
  · apply hne'
    simpa using hcoef.symm
  · intro β' hβ' hβne
    refine HahnSeries.coeff_single_of_ne fun heq => hβne ?_
    have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
    have hd : d β = d β' := mul_left_cancel₀ hN' heq
    exact hinj (Prod.ext ((Set.Finite.mem_toFinset _).mp hβ').1 hd.symm)

end HodgeAtoms.SourceMapInjective
