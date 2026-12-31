module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Polynomial.Laurent

/-!
# The extended Rees algebra of an ideal

For an ideal `J` of a commutative ring `R`, the extended Rees algebra is the `R`-subalgebra
`R[t, J t⁻¹] = ⨁_{m ∈ ℤ} J^{max(-m, 0)} t^m` of the Laurent polynomials `R[t, t⁻¹]`:
the coefficient of `t^m` lies in `J ^ (-m)` for `m ≤ 0` and is arbitrary for `m ≥ 0`.
This is the algebra whose relative spectrum is the deformation to the normal cone
(Fulton, Intersection Theory, 5.1): it contains `R[t]`, and `t` is its deformation parameter.

Proof adapted from AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit
c496df0d9beea9deaeabcea8492605f9a0a2313b,
StacksFrontier/AlgebraicGeometry/DeformationNormalCone/ExtendedRees.lean, Apache-2.0.
Modified: stated as a subalgebra of Mathlib's Laurent polynomials, in the convention of Fulton
(parameter `t`, special fibre `t = 0`), in the style of Mathlib's `reesAlgebra`.
-/

@[expose] public section

namespace HodgeAtoms

open LaurentPolynomial

variable {R : Type*} [CommRing R]

/-- The extended Rees algebra `R[t, J t⁻¹] = ⨁_{m ∈ ℤ} J^{max(-m,0)} t^m` of an ideal `J`,
the subalgebra of the Laurent polynomials `R[t, t⁻¹]` whose coefficient of `t^m` lies in
`J ^ (-m).toNat` for every `m : ℤ`. -/
@[blueprint "def.chow.extended_rees_algebra"]
def extendedReesAlgebra (J : Ideal R) : Subalgebra R R[T;T⁻¹] where
  carrier := { f | ∀ m : ℤ, f.coeff m ∈ J ^ (-m).toNat }
  mul_mem' {f g} hf hg m := by
    classical
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    refine sum_mem fun i _ => ?_
    rw [Finsupp.sum]
    refine sum_mem fun j _ => ?_
    split_ifs with h
    · refine Ideal.pow_le_pow_right (n := (-i).toNat + (-j).toNat) ?_ ?_
      · omega
      · rw [pow_add]; exact Ideal.mul_mem_mul (hf i) (hg j)
    · exact Ideal.zero_mem _
  one_mem' m := by
    rw [← LaurentPolynomial.T_zero, LaurentPolynomial.T, AddMonoidAlgebra.coeff_single]
    rw [Finsupp.single_apply]
    split_ifs with h
    · subst h; simp
    · exact Ideal.zero_mem _
  add_mem' {f g} hf hg m := by
    rw [AddMonoidAlgebra.coeff_add]
    exact Ideal.add_mem _ (hf m) (hg m)
  zero_mem' m := by
    simp
  algebraMap_mem' r m := by
    rw [LaurentPolynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      ← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · subst h; simp
    · exact Ideal.zero_mem _

/-- The ring map `R[t, J t⁻¹] → S[t, J' t⁻¹]` of extended Rees algebras induced by a ring map
`φ : R → S` with `φ(J) ⊆ J'`, applying `φ` to the coefficients and fixing `t`. -/
noncomputable def extendedReesAlgebra.map {S : Type*} [CommRing S] {J : Ideal R}
    {J' : Ideal S} (φ : R →+* S) (h : J.map φ ≤ J') :
    extendedReesAlgebra J →+* extendedReesAlgebra J' :=
  ((AddMonoidAlgebra.mapRingHom ℤ φ).comp (extendedReesAlgebra J).val.toRingHom).codRestrict
    (extendedReesAlgebra J').toSubsemiring fun f m => by
      change (AddMonoidAlgebra.mapRingHom ℤ φ f.1).coeff m ∈ J' ^ (-m).toNat
      rw [AddMonoidAlgebra.coeff_mapRingHom]
      exact Ideal.pow_right_mono h _ (Ideal.map_pow φ J _ ▸ Ideal.mem_map_of_mem φ (f.2 m))

end HodgeAtoms
