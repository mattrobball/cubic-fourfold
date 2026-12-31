module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.triangular

public noncomputable section

namespace HodgeAtoms

open TauCeti
set_option quotPrecheck false

variable {L D K : Type} [CommRing L] [AddCommMonoid D] [LinearOrder K]

local notation "𝓡[" p "," e "," L' "," D' "]" =>
  NovikovSeries (SuperMvPowerSeries p (AlgHom.id L' L')) D' e

local notation "e[" p "," L' "," t "]" =>
  NovikovSeries.single (Prod.fst t) (SuperMvPowerSeries.monomial p (AlgHom.id L' L') (Prod.snd t) 1)

/-- A coefficientwise finitely determined linear ring endomorphism fixing the Novikov
monomials is substitution at its generator images if they have zero origin. -/
theorem novikovSuperSubstitution_of_action [Finite K] {par : K → ZMod 2} {energy : D →+ ℝ}
    (hpos : ∀ β, β ≠ 0 → 0 < energy β) (hfin : ∀ C : ℝ, {d | energy d < C}.Finite)
    (σ : 𝓡[par, energy, L, D] →+* 𝓡[par, energy, L, D])
    (hl : ∀ (a : L) f, σ (a • f) = a • σ f)
    (hq : ∀ d, σ (NovikovSeries.single d 1) = NovikovSeries.single d 1)
    (hd : ∀ d n, ∃ s : Finset (D × (K →₀ ℕ)), ∀ f f' : 𝓡[par, energy, L, D],
      (∀ t ∈ s, (f.coeff t.1).coeff t.2 = (f'.coeff t.1).coeff t.2) →
        ((σ f).coeff d).coeff n = ((σ f').coeff d).coeff n)
    (V : K → 𝓡[par, energy, L, D]) (hV : ∀ i, ((V i).coeff 0).coeff 0 = 0)
    (hx : ∀ i, σ (NovikovSeries.single 0 (SuperMvPowerSeries.X par (AlgHom.id L L) i)) = V i)
    (f : 𝓡[par, energy, L, D]) : NovikovSuperSubstitution par energy V f (σ f) := by
  classical
  obtain ⟨out, hout⟩ := novikovSuperSubstitution_exists hpos hfin V hV f
  suffices σ f = out by rwa [this]
  refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun n => ?_)
  obtain ⟨s, hs⟩ := hd d n
  let s' := (novikovSuper_monomials_finite hpos hfin V hV d n).toFinset
  let g : 𝓡[par, energy, L, D] := ∑ t ∈ s ∪ s', (f.coeff t.1).coeff t.2 • e[par, L, t]
  have hg (t : D × (K →₀ ℕ)) (ht : t ∈ s ∪ s') :
      (f.coeff t.1).coeff t.2 = (g.coeff t.1).coeff t.2 := by
    rw [NovikovSeries.coeff_sum, superCoeff_sum, Finset.sum_eq_single_of_mem t ht]
    · rw [NovikovSeries.coeff_smul, SuperMvPowerSeries.coeff_smul,
        NovikovSeries.coeff_single_same, smul_eq_mul]
      by_cases ho : OddSquarefree par t.2
      · rw [SuperMvPowerSeries.coeff_monomial_same ho, mul_one]
      · rw [SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ ho, zero_mul]
    · intro r _ hr
      rw [NovikovSeries.coeff_smul, SuperMvPowerSeries.coeff_smul, smul_eq_mul]
      by_contra h0
      obtain ⟨h1, h2, -⟩ := novikovSuper_coeff_single_ne_zero (right_ne_zero_of_mul h0)
      exact hr (Prod.ext h1.symm h2.symm)
  rw [hs f g fun t ht => hg t (Finset.mem_union_left _ ht),
    novikovSuperSubstitution_coeff_eq_sum hout d n (s ∪ s')
      (fun t ht => Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr ht))]
  dsimp only [g]
  rw [map_sum, NovikovSeries.coeff_sum, superCoeff_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hl, NovikovSeries.coeff_smul, SuperMvPowerSeries.coeff_smul, smul_eq_mul,
    ← novikovSuper_monomial_X t, map_mul, hq, map_list_prod, List.map_map]
  simp only [Function.comp_def, map_pow, hx]

end HodgeAtoms
