module
public import HodgeAtoms.Nodes.Concepts.vistoli_affine_cone_boundary.DoubleReesBasic
public import Mathlib.Algebra.MonoidAlgebra.MapDomain

public section
namespace HodgeAtoms.Stack
open HodgeAtoms.doubleExtRees

/-- A retraction of the ambient rings respecting both centres splits
the coefficientwise map of double deformations. -/
theorem regularSpecialization_reesEval {R S : Type} [CommRing R] [CommRing S]
    (I J : Ideal R) (K L : Ideal S) (f : R →+* S) (g : S →+* R)
    (gf : g.comp f = RingHom.id R) (hK : K.map g ≤ I) (hL : L.map g ≤ J) :
    ∃ ψ : doubleExtRees K L →+* doubleExtRees I J,
      ψ.comp (algebraMap S _) = (algebraMap R _).comp g ∧
      ∀ (x : doubleExtRees I J) (y : doubleExtRees K L),
        (∀ d, y.val.coeff d = f (x.val.coeff d)) → ψ y = x := by
  let m := (AddMonoidAlgebra.mapRingHom (ℤ × ℤ) g).comp (doubleExtRees K L).val.toRingHom
  have hm : ∀ y, m y ∈ doubleExtRees I J := by
    intro y
    rw [mem_iff]
    intro d
    change (AddMonoidAlgebra.mapRingHom _ g y.val).coeff d ∈ _
    rw [AddMonoidAlgebra.coeff_mapRingHom]
    have h := Ideal.mem_map_of_mem g (coeff_mem K L y d)
    rw [Ideal.map_mul, Ideal.map_pow, Ideal.map_pow] at h
    exact (mul_le_mul' (Ideal.pow_right_mono hK _) (Ideal.pow_right_mono hL _)) h
  let ψ := m.codRestrict (doubleExtRees I J) hm
  refine ⟨ψ, ?_, ?_⟩
  · apply RingHom.ext
    intro y
    apply Subtype.ext
    change AddMonoidAlgebra.mapRingHom _ g (algebraMap S (AddMonoidAlgebra S (ℤ × ℤ)) y) =
      algebraMap R (AddMonoidAlgebra R (ℤ × ℤ)) (g y)
    change AddMonoidAlgebra.mapRingHom _ g (AddMonoidAlgebra.single 0 y) =
      AddMonoidAlgebra.single 0 (g y)
    simp
  · intro x y e
    apply Subtype.ext
    ext d
    change (AddMonoidAlgebra.mapRingHom _ g y.val).coeff d = x.val.coeff d
    rw [AddMonoidAlgebra.coeff_mapRingHom, e]
    exact DFunLike.congr_fun gf _

end HodgeAtoms.Stack
