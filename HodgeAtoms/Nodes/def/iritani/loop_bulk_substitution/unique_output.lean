module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution.api
import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution.api
import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution_linear_part
import HodgeAtoms.Nodes.«def».iritani.admissible_coordinate_inverse.api
public import HodgeAtoms.Nodes.«def».iritani.admissible_coordinate_inverse
import HodgeAtoms.Nodes.«def».iritani.coordinate_inverse
import Mathlib.Data.Matrix.Basic
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.operator
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.origin
import Mathlib.Data.Fintype.Pi

public noncomputable section

open scoped Classical

namespace HodgeAtoms

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- An admissible loop bulk substitution has at most one output. -/
@[blueprint "iritani_loop_substitution_unique_output"]
theorem IsLoopBulkSubstitution_unique_output
    {K D R : Type} [LinearOrder K] [AddCommMonoid D] [CommRing R]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (u : K → 𝒮(p,e,LaurentSeries R))
    (a b b' : 𝒮(p,e,LaurentSeries (LaurentPolynomial R)))
    (h : IsLoopBulkSubstitution p e u a b)
    (h' : IsLoopBulkSubstitution p e u a b') : b = b' := by
  rw [isLoopBulkSubstitution_iff] at h h'
  apply TauCeti.NovikovSeries.ext
  intro d
  apply TauCeti.SuperMvPowerSeries.ext
  funext m
  apply HahnSeries.ext
  funext k
  apply LaurentPolynomial.ext
  intro z
  obtain ⟨az, bz, hab, hsub⟩ := h z
  obtain ⟨az', bz', hab', hsub'⟩ := h' z
  have ha : az = az' := by
    apply TauCeti.NovikovSeries.ext
    intro d'
    apply TauCeti.SuperMvPowerSeries.ext
    funext m'
    apply HahnSeries.ext
    funext k'
    exact (hab d' m' k').1.trans (hab' d' m' k').1.symm
  subst az'
  have hb : bz = bz' := NovikovSuperSubstitution_unique_output p e u az bz bz' hsub hsub'
  have hcoeff := congrArg (fun v : 𝒮(p,e,LaurentSeries R) => ((v.coeff d).coeff m).coeff k) hb
  exact (hab d m k).2.symm.trans (hcoeff.trans (hab' d m k).2)



/-- The linear-part matrix of an admissible coordinate inverse is a two-sided inverse of that of the coordinate family whenever the energy is positive off zero. -/
theorem linearMatrix_isUnit_of_admissible
    {K D L : Type} [Fintype K] [DecidableEq K] [LinearOrder K] [AddCommMonoid D] [CommRing L]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hpos : ∀ β : D, β ≠ 0 → 0 < e β)
    (f F : K → 𝒮(p,e,L))
    (h : IsAdmissibleCoordinateInverse p e f F) :
    IsUnit (Matrix.of fun i j : K => ((F i).coeff 0).coeff (Finsupp.single j 1)) ∧
    IsUnit (Matrix.of fun i j : K => ((f i).coeff 0).coeff (Finsupp.single j 1)) := by
  classical
  rw [isAdmissibleCoordinateInverse_iff] at h
  set A : Matrix K K L := Matrix.of fun i j : K => ((f i).coeff 0).coeff (Finsupp.single j 1)
  set B : Matrix K K L := Matrix.of fun i j : K => ((F i).coeff 0).coeff (Finsupp.single j 1)
  have hF0 : ∀ i, ((F i).coeff 0).coeff 0 = 0 := fun i => (h i).1
  have hf0 : ∀ i, ((f i).coeff 0).coeff 0 = 0 := fun i => by
    have hFf := (h i).2.1
    have h0 := novikovSuperSubstitution_origin hpos (V := F) hF0 hFf
    have hne : (0 : K →₀ ℕ) ≠ Finsupp.single i 1 := by
      intro he
      have := congrArg (fun m : K →₀ ℕ => m i) he
      simp at this
    rw [← h0, TauCeti.NovikovSeries.coeff_single_same,
      TauCeti.SuperMvPowerSeries.coeff_X_ne hne]
  have hAB : ∀ a b, ∑ c, A a c * B c b = if a = b then 1 else 0 := by
    intro a b
    have h1 := @NovikovSuperSubstitution_linear_matrix_inverse L D K _ _ _ _ p e hpos f F hF0
        (fun a => (h a).2.1) a b
    convert h1 using 2; rfl
  have hBA : ∀ a b, ∑ c, B a c * A c b = if a = b then 1 else 0 := by
    intro a b
    have h1 := @NovikovSuperSubstitution_linear_matrix_inverse L D K _ _ _ _ p e hpos F f hf0
        (fun a => (h a).2.2) a b
    convert h1 using 2; rfl
  have hmul : A * B = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact hAB a b
  have hmul' : B * A = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact hBA a b
  constructor
  · exact IsUnit.of_mul_eq_one A hmul'
  · exact IsUnit.of_mul_eq_one B hmul

end HodgeAtoms
