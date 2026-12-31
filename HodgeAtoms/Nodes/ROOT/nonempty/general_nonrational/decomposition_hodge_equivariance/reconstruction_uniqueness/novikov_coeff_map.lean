module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
import TauCeti.RingTheory.NovikovSeries.Functoriality
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.coefficients

public noncomputable section

open TauCeti
namespace HodgeAtoms

local notation "𝒮(" p "," e "," A ")" => NovikovSeries
  (SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- Extend a scalar ring homomorphism through the signed bulk and Novikov variables,
fixing the pure Novikov monomials. -/
theorem novikovSuper_coeff_map
    {D K L A : Type} [AddCommMonoid D] [LinearOrder K] [CommRing L] [CommRing A]
    (p : K → ZMod 2) (e : D →+ ℝ) (ι : L →+* A) :
    ∃ φ : 𝒮(p,e,L) →+* 𝒮(p,e,A),
      (∀ x d m, ((φ x).coeff d).coeff m = ι ((x.coeff d).coeff m)) ∧
      ∀ d, φ (NovikovSeries.single d 1) = NovikovSeries.single d 1 := by
  classical
  let ρ : SuperMvPowerSeries p (AlgHom.id L L) →+* SuperMvPowerSeries p (AlgHom.id A A) :=
    { toFun := fun f => ⟨fun n => ι (f.coeff n), fun hn => by
        rw [f.coeff_eq_zero_of_not_oddSquarefree hn, map_zero]⟩
      map_zero' := by
        refine SuperMvPowerSeries.ext (funext fun n => ?_)
        exact map_zero ι
      map_one' := by
        refine SuperMvPowerSeries.ext (funext fun n => ?_)
        change ι ((1 : SuperMvPowerSeries p (AlgHom.id L L)).coeff n) =
          (1 : SuperMvPowerSeries p (AlgHom.id A A)).coeff n
        rw [SuperMvPowerSeries.coeff_one, SuperMvPowerSeries.coeff_one]
        split_ifs <;> simp only [map_one, map_zero]
      map_add' := fun f g => SuperMvPowerSeries.ext (funext fun n =>
        map_add ι (f.coeff n) (g.coeff n))
      map_mul' := by
        intro f g
        refine SuperMvPowerSeries.ext_of_oddSquarefree fun n hn => ?_
        change ι ((f * g).coeff n) = _
        rw [superCoeff_mul f g hn, superCoeff_mul _ _ hn, map_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        change ι (((-1 : ℤˣ) ^ koszulExponent p q.1 q.2) •
          (f.coeff q.1 * g.coeff q.2)) = ((-1 : ℤˣ) ^ koszulExponent p q.1 q.2) •
          (ι (f.coeff q.1) * ι (g.coeff q.2))
        rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ koszulExponent p q.1 q.2) with h | h
        · rw [h, one_smul, one_smul, map_mul]
        · rw [h, Units.neg_smul, one_smul, Units.neg_smul, one_smul, map_neg, map_mul] }
  let φ : 𝒮(p,e,L) →+* 𝒮(p,e,A) :=
    NovikovSeries.mapRingHom ρ (AddMonoidHom.id D) NovikovSeries.exists_period_rescale_id
  have hc (x : 𝒮(p,e,L)) (d : D) (m : K →₀ ℕ) :
      ((φ x).coeff d).coeff m = ι ((x.coeff d).coeff m) := by
    dsimp only [φ]
    rw [NovikovSeries.mapRingHom_apply, NovikovSeries.coeff_map_id_right]
    rfl
  have hsingle (d : D) : φ (NovikovSeries.single d 1) = NovikovSeries.single d 1 := by
    dsimp only [φ]
    rw [NovikovSeries.mapRingHom_apply, NovikovSeries.map_single]
    exact congrArg (NovikovSeries.single d) (map_one ρ)
  exact ⟨φ, hc, hsingle⟩

end HodgeAtoms
