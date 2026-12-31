module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.trivial_torus_borel_rational_coordinates.tensor_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.weight_power_ne_zero
import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.cohomology_cup_algebra

public noncomputable section
open CategoryTheory MonoidalCategory AlgebraicTopology.Singular
namespace HodgeAtoms

/-- Testing only the top-degree component after the complementary powers of
the weight-one class detects the entire cohomology class on projective space. -/
theorem bigJFixed_projective_detect (n : ℕ) :
    let P := TopCat.of (TauCeti.ComplexProjectiveSpace n)
    let L := DirectSum.of (fun j => stageCoh P j) 2 (weightOneChernClass n)
    ∀ x y : OrdinaryCohomologyRing P ℂ,
      (∀ i ≤ n, (L ^ i * x) (2*n) = (L ^ i * y) (2*n)) → x = y := by
  classical
  intro P L x y h
  let z := x - y
  have hz (i : ℕ) (hi : i ≤ n) : (L ^ i * z) (2*n) = 0 := by
    unfold z
    rw [mul_sub, DFinsupp.sub_apply, h i hi, sub_self]
  apply sub_eq_zero.mp
  change z = 0
  apply DFinsupp.ext
  intro d
  by_cases hd : d ≤ 2*n
  case neg =>
    have := ModuleCat.subsingleton_of_isZero
      (TauCeti.ComplexProjectiveSpace.isZero_singularCohomology_of_lt (n := n) (m := d)
        (ModuleCat.of ℂ ℂ) (ModuleCat.of ℂ ℂ) (by omega))
    exact Subsingleton.elim _ _
  rcases Nat.even_or_odd d with ⟨m,hm⟩ | ho
  · rw [← two_mul] at hm
    subst d
    have hmn : m ≤ n := by omega
    let e := TauCeti.ComplexProjectiveSpace.singularCohomologyEquivSelf ℂ
      (ModuleCat.of ℂ ℂ) (n := n) (i := m) hmn
    let w := (singularCohomologyCupPower P (K := ℂ) (weightOneChernClass n)).1 m
    have hw : (e w : ℂ) ≠ 0 :=
      fun he => weightOneChernClass_cupPower_ne_zero n m hmn (e.map_eq_zero_iff.mp he)
    let a := (e (z (2*m)) : ℂ) / e w
    have ha : z (2*m) = a • w := by
      apply e.injective
      rw [map_smul]
      exact (div_mul_cancel₀ _ hw).symm
    let inc := DirectSum.lof ℂ ℕ (fun j => stageCoh P j)
    have hs : inc (2*m) (z (2*m)) = a • L ^ m := by
      rw [ha, map_smul]
      exact congrArg (a • ·) (pow_of_two_cupPower (X := P) (weightOneChernClass n) m).symm
    have H := hz (n-m) (by omega)
    conv_lhs at H => rw [← DirectSum.sum_support_of z, Finset.mul_sum, DFinsupp.finsetSum_apply]
    rw [Finset.sum_eq_single (2*m)] at H
    · change (L ^ (n-m) * inc (2*m) (z (2*m))) (2*n) = 0 at H
      rw [hs, mul_smul_comm, ← pow_add, Nat.sub_add_cancel hmn, DFinsupp.smul_apply] at H
      have hn : (L ^ n) (2*n) ≠ 0 := by
        unfold L
        rw [pow_of_two_cupPower, DirectSum.of_eq_same]
        exact weightOneChernClass_cupPower_ne_zero n n le_rfl
      have h0 := (smul_eq_zero.mp H).resolve_right hn
      rw [ha, h0, zero_smul]
      rfl
    · intro j _ hj
      unfold L
      rw [pow_of_two_cupPower]
      erw [DirectSum.of_mul_of (A := fun j => stageCoh P j) (i := 2*(n-m)) (j := j)
        ((singularCohomologyCupPower P (K := ℂ) (weightOneChernClass n)).1 (n-m)) (z j)]
      exact DirectSum.of_eq_of_ne _ _ _ (by omega)
    · intro hm
      have h0 : z (2*m) = 0 := by
        by_contra hc
        exact hm (DFinsupp.mem_support_iff.mpr hc)
      rw [h0, map_zero, mul_zero]
      rfl
  · have := ModuleCat.subsingleton_of_isZero
      (TauCeti.ComplexProjectiveSpace.isZero_singularCohomology_of_odd (n := n)
        (ModuleCat.of ℂ ℂ) (ModuleCat.of ℂ ℂ) ho)
    exact Subsingleton.elim _ _

end HodgeAtoms
