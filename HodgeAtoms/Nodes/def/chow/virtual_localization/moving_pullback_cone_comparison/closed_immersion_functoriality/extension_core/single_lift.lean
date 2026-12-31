module
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import TauCeti.Algebra.Homology.HomologicalComplex.ZeroDifferential

public section
open CategoryTheory HomologicalComplex
open DerivedCategory (Q)

namespace HodgeAtoms

theorem coneSpecialization_singleLift {B : Type*} [Category* B] [Abelian B]
    [HasDerivedCategory B] {K : CochainComplex B ℤ} [K.IsStrictlyLE 0] {J : B}
    (t : Q.obj (K⟦(1 : ℤ)⟧) ⟶ Q.obj ((CochainComplex.singleFunctor B (-1)).obj J)) :
    ∃ u, Q.map u = t := by
  have := K.isStrictlyLE_shift 0 1 (-1) (by decide)
  obtain ⟨Y, hge, hle, g, s, hs, rfl⟩ :=
    DerivedCategory.left_fac_of_isStrictlyLE_of_isStrictlyGE (-1) (-1) t
  rw [DerivedCategory.isIso_Q_map_iff_quasiIso] at hs
  have : IsIso s := by
    refine isIso_of_quasiIso_of_d_eq_zero s (fun _ _ => rfl) ?_
    intro i j
    by_cases h : (ComplexShape.up ℤ).Rel i j
    · change i + 1 = j at h
      by_cases hi : i < -1
      · exact (Y.isZero_of_isStrictlyGE (-1) i hi).eq_of_src _ _
      · exact (Y.isZero_of_isStrictlyLE (-1) j (by omega)).eq_of_tgt _ _
    · exact Y.shape i j h
  exact ⟨g ≫ inv s, by rw [Functor.map_comp, Functor.map_inv]⟩

end HodgeAtoms
