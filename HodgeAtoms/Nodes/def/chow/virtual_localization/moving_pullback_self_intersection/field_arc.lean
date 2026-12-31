module

public import HodgeAtoms.Nodes.«def».chow.extended_rees_algebra.saturation_special_fibre

public section

open LaurentPolynomial

namespace HodgeAtoms

universe u

/-- A field point of the centre extends to an integral family in the Rees chart
with nonzero parameter. Its specialization evaluates the constant coefficient. -/
theorem extendedReesAlgebra.exists_field_arc {R k : Type u} [CommRing R] [Field k]
    (J : Ideal R) (φ : R →+* k) (hφ : J ≤ RingHom.ker φ) :
    ∃ (A : Type u) (_ : CommRing A) (_ : IsDomain A) (ι : k →+* A)
      (g : extendedReesAlgebra J →+* A) (e : A →+* k),
      (∀ r, g (algebraMap R (extendedReesAlgebra J) r) = ι (φ r)) ∧
      g (extendedReesAlgebra.param J) ≠ 0 ∧
      (∀ b, e (ι b) = b) ∧
      (∀ x, e (g x) = φ ((x : LaurentPolynomial R).coeff 0)) ∧
      e (g (extendedReesAlgebra.param J)) = 0 := by
  let I : Ideal k := ⊥
  let A := extendedReesAlgebra I
  have h : J.map φ ≤ I := Ideal.map_le_iff_le_comap.mpr hφ
  let g := extendedReesAlgebra.map φ h
  let e : A →+* k := (RingEquiv.quotientBot k).toRingHom.comp
    ((specialFibreHom I I le_rfl).comp (extendedReesAlgebra.symbol I).toRingHom)
  have he (x : A) : e x = (x : LaurentPolynomial k).coeff 0 := by
    change RingEquiv.quotientBot k
      (specialFibreHom I I le_rfl (extendedReesAlgebra.symbol I x)) = _
    rw [specialFibreHom_symbol_apply, RingEquiv.quotientBot_mk]
  have ht : (g (extendedReesAlgebra.param J) : LaurentPolynomial k) = T 1 := by
    change AddMonoidAlgebra.mapRingHom ℤ φ
      (extendedReesAlgebra.param J : LaurentPolynomial R) = _
    rw [extendedReesAlgebra.param_coe, LaurentPolynomial.T,
      AddMonoidAlgebra.mapRingHom_single, map_one, LaurentPolynomial.T]
  refine ⟨A, inferInstance, inferInstance, algebraMap k A, g, e, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    apply Subtype.ext
    change AddMonoidAlgebra.mapRingHom ℤ φ (algebraMap R (LaurentPolynomial R) r) =
      algebraMap k (LaurentPolynomial k) (φ r)
    simp only [LaurentPolynomial.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, ← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.mapRingHom_single]
  · intro hz
    rw [hz] at ht
    exact (LaurentPolynomial.isUnit_T (R := k) 1).ne_zero ht.symm
  · intro b
    rw [he]
    change (algebraMap k (LaurentPolynomial k) b).coeff 0 = b
    rw [LaurentPolynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      ← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  · intro x
    rw [he]
    exact AddMonoidAlgebra.coeff_mapRingHom φ x.val 0
  · rw [he, ht, LaurentPolynomial.T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      ite_eq_right one_ne_zero]

end HodgeAtoms
