module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.«def».iritani.admissible_coordinate_inverse
import HodgeAtoms.Nodes.«def».iritani.admissible_coordinate_inverse.api
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.inverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.admissible_coordinate_inverse_exists_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.ramified_inverse_coefficients
public noncomputable section

open TauCeti
open scoped Classical

namespace HodgeAtoms

local notation "𝒮(" p "," e "," A ")" => NovikovSeries
  (SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- The admissible inverse of ramified coordinates has zero constant term, the parity of the
corresponding coordinate, and is the ramification of the inverse. -/
theorem kirwanSliceSeries_substitution_data
    {D K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hp : ∀ d, d ≠ 0 → 0 < e d)
    (hfin : ∀ c : ℝ, {d | e d < c}.Finite)
    (stride : ℕ) (hs : 0 < stride)
    (T V Tθ Vθ : K → 𝒮(p,e,LaurentSeries ℂ))
    (h0 : ∀ i, ((T i).coeff 0).coeff 0 = 0)
    (h1 : ∀ i j, ((T i).coeff 0).coeff (Finsupp.single j 1) = if i = j then 1 else 0)
    (hpar : ∀ i d m, ((T i).coeff d).coeff m ≠ 0 → (TauCeti.oddDegree p m : ZMod 2) = p i)
    (hTθ : ∀ i d m k, (((Tθ i).coeff d).coeff m).coeff k =
      if (stride : ℤ) ∣ k then (((T i).coeff d).coeff m).coeff (k / stride) else 0)
    (hV : IsAdmissibleCoordinateInverse p e T V)
    (hVθ : IsAdmissibleCoordinateInverse p e Tθ Vθ) :
    (∀ i, ((Vθ i).coeff 0).coeff 0 = 0) ∧
    (∀ i d n, ((Vθ i).coeff d).coeff n ≠ 0 →
      (TauCeti.oddDegree p n : ZMod 2) = p i) ∧
    (∀ i d m k, (((Vθ i).coeff d).coeff m).coeff k =
      if (stride : ℤ) ∣ k then (((V i).coeff d).coeff m).coeff (k / stride) else 0) := by
  classical
  have hzero_add : ∀ a : LaurentSeries ℂ, a + a = 0 → a = 0 := fun a ha =>
    HahnSeries.ext (funext fun k => by
      have h3 := congrArg (fun x : LaurentSeries ℂ => x.coeff k) ha
      exact add_self_eq_zero.mp (HahnSeries.coeff_add.symm.trans h3))
  obtain ⟨W, hW0, hWpar, hWT, hTW⟩ :=
    novikovSuper_exists_inverse hp hfin hzero_add h0 h1 hpar
  have hW : IsAdmissibleCoordinateInverse p e T W := by
    rw [isAdmissibleCoordinateInverse_iff]
    intro i
    exact ⟨hW0 i, hWT i, hTW i⟩
  obtain ⟨_, _, hunique⟩ :=
    isAdmissibleCoordinateInverse_existsUnique p e hp hfin T h0 h1 hpar
  have hVW : V = W := (hunique V hV).trans (hunique W hW).symm
  have hVpar : ∀ i d n, ((V i).coeff d).coeff n ≠ 0 →
      (TauCeti.oddDegree p n : ZMod 2) = p i := by
    intro i d n hne
    apply hWpar i d n
    simpa only [show V i = W i from congrFun hVW i] using hne
  have hcoeff := admissibleInverse_ramify p e hp hfin stride hs T V Tθ Vθ
    h0 h1 hpar hTθ hV hVθ
  refine ⟨?_, ?_, hcoeff⟩
  · intro i
    exact ((isAdmissibleCoordinateInverse_iff p e Tθ Vθ).mp hVθ i).1
  · intro i d n hne
    have hVne : ((V i).coeff d).coeff n ≠ 0 := by
      intro hz
      apply hne
      apply HahnSeries.ext
      funext k
      rw [hcoeff i d n k, hz]
      split_ifs <;> rfl
    exact hVpar i d n hVne

end HodgeAtoms
