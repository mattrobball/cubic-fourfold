module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution
import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution_linear_part

public section

namespace HodgeAtoms

open TauCeti
open scoped Classical

set_option quotPrecheck false

variable {L D K : Type} [CommRing L] [AddCommMonoid D] [Fintype K] [LinearOrder K]

local notation "𝓡[" p "," e "," L' "," D' "]" =>
  NovikovSeries (SuperMvPowerSeries p (AlgHom.id L' L')) D' e

/-- Let `T` be a family whose linear part at the class zero is the identity and `V` a family without
constant term at the class zero which inverts it. Substituting `V` into a series does not change
its linear coefficients at the class zero. -/
theorem novikovSuperSubstitution_linear_of_identity {par : K → ZMod 2} {energy : D →+ ℝ}
    (hpos : ∀ β, β ≠ 0 → 0 < energy β) {T V : K → 𝓡[par, energy, L, D]}
    (hV : ∀ a, ((V a).coeff 0).coeff 0 = 0)
    (hT : ∀ a b, a ≠ b → ((T a).coeff 0).coeff (Finsupp.single b 1) = 0)
    (hT1 : ∀ a, ((T a).coeff 0).coeff (Finsupp.single a 1) = 1)
    (hTV : ∀ a, NovikovSuperSubstitution par energy V (T a)
      (NovikovSeries.single 0 (SuperMvPowerSeries.X par (AlgHom.id L L) a)))
    {f out : 𝓡[par, energy, L, D]} (h : NovikovSuperSubstitution par energy V f out) (b : K) :
    (out.coeff 0).coeff (Finsupp.single b 1) = (f.coeff 0).coeff (Finsupp.single b 1) := by
  have hVlin (a c : K) : ((V a).coeff 0).coeff (Finsupp.single c 1) = if a = c then 1 else 0 := by
    have h1 := NovikovSuperSubstitution_linear_matrix_inverse par energy hpos T V hV hTV a c
    rw [Finset.sum_eq_single a (fun e _ he => by rw [hT a e he.symm, zero_mul])
      (fun he => absurd (Finset.mem_univ _) he), hT1, one_mul] at h1
    exact h1
  rw [NovikovSuperSubstitution_linear_coeff par energy hpos V hV f out h b,
    Finset.sum_eq_single b (fun e _ he => by rw [hVlin, ite_eq_right he, mul_zero])
      (fun he => absurd (Finset.mem_univ _) he), hVlin, ite_eq_left rfl, mul_one]

end HodgeAtoms
