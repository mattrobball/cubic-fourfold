module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.Node.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Hironaka.Scheme.BlowUp.FlatColon
import Mathlib.Tactic.LinearCombination

public section

open MvPolynomial TauCeti TauCeti.NodeAlgebra IsLocalRing

namespace HodgeAtoms

/-- The mixed coefficient detects the smoothing parameter even over a
nonreduced base. -/
theorem bigJFixed_node_coefficient {R : Type*} [CommRing R] (a : R)
    (p u v c : MvPolynomial (Fin 2) R)
    (h : X 0 * X 1 * p - (X 0 ^ 2 * u + X 1 ^ 2 * v) = (X 0 * X 1 - C a) * c) :
    a * constantCoeff c = 0 ∧
      constantCoeff p = constantCoeff c - a * c.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) := by
  constructor
  · have h₀ := congrArg constantCoeff h
    simpa using h₀.symm
  · let x : Fin 2 →₀ ℕ := Finsupp.single 0 1
    let y : Fin 2 →₀ ℕ := Finsupp.single 1 1
    have hxy (z : MvPolynomial (Fin 2) R) :
        (X 0 * X 1 * z).coeff (x + y) = constantCoeff z := by
      rw [mul_assoc, coeff_X_mul, constantCoeff_eq]
      simpa using coeff_X_mul (0 : Fin 2 →₀ ℕ) 1 z
    have hxx : (X 0 ^ 2 * u).coeff (x + y) = 0 := by
      rw [sq, mul_assoc, coeff_X_mul, coeff_X_mul']
      simp [y]
    have hyy : (X 1 ^ 2 * v).coeff (x + y) = 0 := by
      rw [add_comm x y, sq, mul_assoc, coeff_X_mul, coeff_X_mul']
      simp [x]
    rw [sub_mul] at h
    have h₁ := congrArg (fun z : MvPolynomial (Fin 2) R => z.coeff (x + y)) h
    simpa only [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.sub_apply, Finsupp.add_apply, hxy, hxx, hyy, coeff_C_mul, add_zero, sub_zero] using h₁

/-- In a flat chart of xy=a at the node, a coordinate transformation preserving
xy with nontrivial action on the mixed term forces a to vanish in the local base. -/
theorem bigJFixed_node_persistence {R : Type*} [CommRing R] (a : R)
    {B : Type*} [CommRing B] [IsLocalRing B]
    [Algebra (NodeAlgebra R a) B] [Module.Flat (NodeAlgebra R a) B]
    (hlocal : IsLocalHom ((residue B).comp ((algebraMap (NodeAlgebra R a) B).comp
      (algebraMap R (NodeAlgebra R a)))))
    (hnode : ∀ i, residue B (algebraMap (NodeAlgebra R a) B (coord a i)) = 0)
    (b c d e : B) (hw : residue B (b * e + c * d) ≠ 1) :
    let x := algebraMap (NodeAlgebra R a) B (coord a 0)
    let y := algebraMap (NodeAlgebra R a) B (coord a 1)
    (b*x + c*y) * (d*x + e*y) = x*y → a = 0 := by
  intro x y he
  let A := NodeAlgebra R a
  let f := algebraMap A B
  let I : Ideal A := Ideal.span {coord a 0 ^ 2, coord a 1 ^ 2}
  let z : A := coord a 0 * coord a 1
  let J : Ideal A := Ideal.span {z}
  have hone : (1 : B) ∈ (I.colon (J : Set A)).map f := by
    rw [Ideal.map_colon_of_fg_of_flat I J (Submodule.fg_span_singleton z)]
    rw [show J.map f = Ideal.span {f z} by simp [J, Ideal.map_span],
      Ideal.mem_colon_span_singleton, one_mul]
    have hu : IsUnit (1 - (b * e + c * d)) := by
      rw [← residue_ne_zero_iff_isUnit, map_sub, map_one, sub_ne_zero]
      exact Ne.symm hw
    have hm : (1 - (b * e + c * d)) * f z ∈ I.map f := by
      simp only [I, Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_pow,
        z, map_mul, Ideal.mem_span_pair]
      refine ⟨b*d, c*e, ?_⟩
      change b*d*x^2 + c*e*y^2 = (1 - (b*e + c*d)) * (x*y)
      linear_combination he
    obtain ⟨w, hw'⟩ := hu
    rw [← hw'] at hm
    simpa [← mul_assoc] using (I.map f).mul_mem_left (↑w⁻¹ : B) hm
  let k := (residue B).comp f
  let l := k.comp (algebraMap R A)
  have hl : l a = 0 := by
    change residue B (f (algebraMap R A a)) = 0
    rw [← coord_zero_mul_coord_one, map_mul, map_mul, hnode, zero_mul]
  have hk : k.comp (mk a).toRingHom = l.comp constantCoeff := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change k (mk a (C r)) = l (constantCoeff (C r : MvPolynomial (Fin 2) R))
      rw [constantCoeff_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      rfl
    · intro i
      change k (mk a (X i)) = l (constantCoeff (X i : MvPolynomial (Fin 2) R))
      rw [mk_X, constantCoeff_X, map_zero]
      exact hnode i
  by_contra ha
  have hle : (I.colon (J : Set A)).map f ≤ RingHom.ker (residue B) := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro r hr
    obtain ⟨p, rfl⟩ := mk_surjective a r
    obtain ⟨U, V, huv⟩ := Ideal.mem_span_pair.mp (Ideal.mem_colon_span_singleton.mp hr)
    obtain ⟨u, rfl⟩ := mk_surjective a U
    obtain ⟨v, rfl⟩ := mk_surjective a V
    have hker : X 0 * X 1 * p - (X 0 ^ 2 * u + X 1 ^ 2 * v) ∈
        RingHom.ker (mk a).toRingHom := by
      rw [RingHom.mem_ker]
      simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_sub, map_add,
        map_mul, map_pow, mk_X, sub_eq_zero]
      rw [mul_comm _ (mk a p), mul_comm _ (mk a u), mul_comm _ (mk a v)]
      exact huv.symm
    rw [AlgHom.toRingHom_eq_coe, ker_mk, Ideal.mem_span_singleton] at hker
    obtain ⟨q, hq⟩ := hker
    obtain ⟨hz, hp⟩ := bigJFixed_node_coefficient a p u v q hq
    change (k.comp (mk a).toRingHom) p = 0
    rw [hk, RingHom.comp_apply, hp, map_sub, map_mul, hl, zero_mul, sub_zero]
    by_contra hq'
    have : IsLocalHom l := hlocal
    have hu := isUnit_of_map_unit l _ (isUnit_iff_ne_zero.mpr hq')
    exact ha (hu.mul_left_cancel (by rw [mul_comm, hz, mul_zero]))
  have bad : residue B 1 = 0 := hle hone
  rw [map_one] at bad
  exact one_ne_zero bad

end HodgeAtoms
