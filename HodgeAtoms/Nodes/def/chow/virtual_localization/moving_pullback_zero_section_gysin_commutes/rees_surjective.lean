module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_zero_section_gysin_commutes.rees_adjoin
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_zero_section_gysin_commutes.rees_adjoin.api

public section

set_option quotPrecheck false

open LaurentPolynomial Ideal.extendedReesAlgebra

namespace HodgeAtoms

universe u v

variable {R : Type u} [CommRing R]

/-- The global map `reesTowerGlobal I ι` is surjective onto the extended Rees algebra of
`J = reesTowerIdeal I ι`. -/
theorem reesTowerGlobal_surjective (I : Ideal R) (ι : Type v) [Fintype ι] :
    ∀ x ∈ (reesTowerIdeal I ι).extendedReesAlgebra,
      ∃ y : MvPolynomial ι I.extendedReesAlgebra, reesTowerGlobal I ι y = x := by
  intro x hx
  rw [← (reesTowerIdeal I ι).adjoin_eq_extendedReesAlgebra] at hx
  let K : Ideal (MvPolynomial ι R) :=
    { carrier := {a | ∃ y : MvPolynomial ι I.extendedReesAlgebra,
          reesTowerGlobal I ι y =
            LaurentPolynomial.C a * (T 1 : LaurentPolynomial (MvPolynomial ι R))}
      zero_mem' := by
        refine ⟨0, ?_⟩
        simp
      add_mem' := by
        rintro a b ⟨ya, hya⟩ ⟨yb, hyb⟩
        refine ⟨ya + yb, ?_⟩
        rw [map_add, hya, hyb, map_add]
        ring
      smul_mem' := by
        rintro c a ⟨y, hy⟩
        refine ⟨reesTowerScalingHom I ι c * y, ?_⟩
        rw [map_mul, reesTowerGlobal_scalingHom_apply, hy]
        simp only [smul_eq_mul, map_mul]
        ring }
  have hI : I.map (MvPolynomial.C : R →+* MvPolynomial ι R) ≤ K := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    refine ⟨MvPolynomial.C ⟨LaurentPolynomial.C a * (T 1 : LaurentPolynomial R), ?_⟩, ?_⟩
    · exact Ideal.C_mul_T_mem_extendedReesAlgebra_iff.mpr (by simpa using ha)
    · rw [reesTowerGlobal_C]
      change reesTowerLaurentHom ι (LaurentPolynomial.C a * (T 1 : LaurentPolynomial R)) =
        LaurentPolynomial.C (MvPolynomial.C a) *
          (T 1 : LaurentPolynomial (MvPolynomial ι R))
      rw [reesTowerLaurentHom_C_mul_T]
  have hX : Ideal.span (Set.range fun i : ι => (MvPolynomial.X i : MvPolynomial ι R)) ≤ K := by
    rw [Ideal.span_le]
    rintro a ⟨i, rfl⟩
    exact ⟨MvPolynomial.X i, reesTowerGlobal_X I ι i⟩
  have hJ : reesTowerIdeal I ι ≤ K := by
    rw [reesTowerIdeal_eq I ι]
    exact sup_le hI hX
  refine Algebra.adjoin_induction
    (p := fun x _ => ∃ y : MvPolynomial ι I.extendedReesAlgebra,
      reesTowerGlobal I ι y = x) ?_ ?_ ?_ ?_ hx
  · rintro x (rfl | ⟨a, ha, rfl⟩)
    · exact ⟨MvPolynomial.C (tInv I), reesTowerGlobal_tInv I ι⟩
    · exact hJ ha
  · intro r
    refine ⟨reesTowerScalingHom I ι r, ?_⟩
    rw [reesTowerGlobal_scalingHom_apply]
    simp [LaurentPolynomial.algebraMap_apply]
  · intro x y _ _ hpx hpy
    rcases hpx with ⟨yx, hx'⟩
    rcases hpy with ⟨yy, hy'⟩
    exact ⟨yx + yy, by rw [map_add, hx', hy']⟩
  · intro x y _ _ hpx hpy
    rcases hpx with ⟨yx, hx'⟩
    rcases hpy with ⟨yy, hy'⟩
    exact ⟨yx * yy, by rw [map_mul, hx', hy']⟩
