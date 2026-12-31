module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rees_match
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rees_fixed
public import Mathlib.Algebra.MvPolynomial.Basic

public section
open MvPolynomial
namespace HodgeAtoms.Stack
open HodgeAtoms.doubleExtRees

/-- An extension to a polynomial stabilization is determined by its
restriction to the old deformation and the values on the new normal symbols. -/
theorem regularSpecialization_reesPolynomialExt {R F σ : Type} [CommRing R] [CommRing F]
    (I J : Ideal R) (K L : Ideal (MvPolynomial σ R)) (hk : I.map C = K)
    (hl : J.map C ⊔ Ideal.span (Set.range (X : σ → MvPolynomial σ R)) = L)
    (φ : doubleExtRees I J →+* doubleExtRees K L)
    (coef : ∀ a d, (φ a).val.coeff d = C (a.val.coeff d))
    (x y : doubleExtRees K L →+* F) (eq : x.comp φ = y.comp φ)
    (h : ∀ i, ∃ z : doubleExtRees K L, z.val = AddMonoidAlgebra.single (0,1) (X i) ∧ x z = y z) :
    x = y := by
  have sym (a : doubleExtRees I J) (d : ℤ × ℤ) (r : R)
      (ha : a.val = AddMonoidAlgebra.single d r) :
      (φ a).val = AddMonoidAlgebra.single d (C r) := by
    ext l : 2
    rw [coef, ha]
    by_cases hd : d = l <;> simp [AddMonoidAlgebra.coeff_single, hd]
  have hv : x (v K L) = y (v K L) := by
    have ev : φ (v I J) = v K L := by
      apply Subtype.ext
      rw [sym _ _ _ (v_val I J), v_val, map_one]
    rw [← ev]
    exact DFunLike.congr_fun eq _
  have hb : x.comp (algebraMap _ _) = y.comp (algebraMap (MvPolynomial σ R) _) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have e : φ (algebraMap R _ r) = algebraMap (MvPolynomial σ R) _ (C r) :=
        Subtype.ext (sym (algebraMap R _ r) 0 r rfl)
      rw [RingHom.comp_apply, RingHom.comp_apply, ← e]
      exact DFunLike.congr_fun eq _
    · intro i
      obtain ⟨z, ez, hz⟩ := h i
      have e : algebraMap (MvPolynomial σ R) (doubleExtRees K L) (X i) = v K L * z := by
        apply Subtype.ext
        rw [Subalgebra.coe_mul, v_val, ez, AddMonoidAlgebra.single_mul_single, one_mul]
        rfl
      rw [RingHom.comp_apply, RingHom.comp_apply, e, map_mul, map_mul, hv, hz]
  refine regularSpecialization_reesExt K L x y hb ?_ hv
    (regularSpecialization_reesFixed I J K L C hk φ coef x y hb eq) ?_
  · have eu : φ (u I J) = u K L := by
      apply Subtype.ext
      rw [sym _ _ _ (u_val I J), u_val, map_one]
    rw [← eu]
    exact DFunLike.congr_fun eq _
  · have hs : Ideal.span (C '' (J : Set R) ∪ Set.range (X : σ → MvPolynomial σ R)) = L := by
      rw [Ideal.span_union]
      exact hl
    have aux := regularSpecialization_reesDifference K L y x _ rfl hb 0
      (by intros; simp) _ hs
    have gen : ∀ r ∈ C '' (J : Set R) ∪ Set.range (X : σ → MvPolynomial σ R),
        ∃ z : doubleExtRees K L, z.val = AddMonoidAlgebra.single (0,1) r ∧ x z - y z = 0 := by
      rintro _ (⟨r, hr, rfl⟩ | ⟨i, rfl⟩)
      · let z := mono I J (0,1) r (by simpa using hr)
        exact ⟨φ z, sym z _ _ (mono_val _ _ _ _ _), sub_eq_zero.mpr (DFunLike.congr_fun eq z)⟩
      · obtain ⟨z, ez, hz⟩ := h i
        exact ⟨z, ez, sub_eq_zero.mpr hz⟩
    exact fun r hr z hz => sub_eq_zero.mp (aux gen r hr z hz)

end HodgeAtoms.Stack
