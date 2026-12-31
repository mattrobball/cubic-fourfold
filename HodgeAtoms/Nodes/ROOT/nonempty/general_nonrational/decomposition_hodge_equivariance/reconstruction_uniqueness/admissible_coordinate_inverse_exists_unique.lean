module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.admissible_coordinate_inverse
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.LaurentSeries
import HodgeAtoms.Nodes.«def».iritani.admissible_coordinate_inverse.api
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.inverse

public noncomputable section

open TauCeti

namespace HodgeAtoms

set_option quotPrecheck false

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- If a family of Novikov super series starts at the coordinate generators and has the
prescribed parity, then it has a unique admissible coordinate inverse in the sense of
`IsAdmissibleCoordinateInverse`. -/
theorem isAdmissibleCoordinateInverse_existsUnique
    {D K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hpos : ∀ d, d ≠ 0 → 0 < e d)
    (hfin : ∀ C : ℝ, {d | e d < C}.Finite)
    (f : K → 𝒮(p, e, LaurentSeries ℂ))
    (hf0 : ∀ i, ((f i).coeff 0).coeff 0 = 0)
    (hf1 : ∀ i j, ((f i).coeff 0).coeff (Finsupp.single j 1) = if i = j then 1 else 0)
    (hfp : ∀ (i : K) (d : D) (m : K →₀ ℕ),
      ((f i).coeff d).coeff m ≠ 0 → (TauCeti.oddDegree p m : ZMod 2) = p i) :
    ∃! F : K → 𝒮(p, e, LaurentSeries ℂ), IsAdmissibleCoordinateInverse p e f F := by
  classical
  have h2 : ∀ a : LaurentSeries ℂ, a + a = 0 → a = 0 := fun a ha =>
    HahnSeries.ext (funext fun k => by
      have h3 := congrArg (fun x : LaurentSeries ℂ => x.coeff k) ha
      exact add_self_eq_zero.mp (HahnSeries.coeff_add.symm.trans h3))
  obtain ⟨V, hV0, -, hVT, hTV⟩ := novikovSuper_exists_inverse hpos hfin h2 hf0 hf1 hfp
  have hV : IsAdmissibleCoordinateInverse p e f V := by
    rw [isAdmissibleCoordinateInverse_iff]
    intro i
    exact ⟨hV0 i, hVT i, hTV i⟩
  refine ⟨V, hV, ?_⟩
  intro F hF
  rw [isAdmissibleCoordinateInverse_iff] at hF
  funext i
  exact novikovSuperSubstitution_injective hpos hfin hf0 hf1 (hF i).2.2
    ((isAdmissibleCoordinateInverse_iff p e f V).mp hV i).2.2

end HodgeAtoms
