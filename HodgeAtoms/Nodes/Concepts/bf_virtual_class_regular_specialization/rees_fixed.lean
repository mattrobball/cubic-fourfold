module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rees_difference

public section
namespace HodgeAtoms.Stack
open HodgeAtoms.doubleExtRees

/-- The extended first ideal leaves no freedom in the first normal
coordinates after the ambient point and the point below have been fixed. -/
theorem regularSpecialization_reesFixed {R S F : Type} [CommRing R] [CommRing S] [CommRing F]
    (I J : Ideal R) (K L : Ideal S) (p : R →+* S) (hK : I.map p = K)
    (φ : doubleExtRees I J →+* doubleExtRees K L)
    (coef : ∀ a d, (φ a).val.coeff d = p (a.val.coeff d))
    (x y : doubleExtRees K L →+* F)
    (hx : x.comp (algebraMap S _) = y.comp (algebraMap S _)) (hy : x.comp φ = y.comp φ) :
    ∀ r ∈ K, ∀ z : doubleExtRees K L,
      z.val = AddMonoidAlgebra.single (1,0) r → x z = y z := by
  let e := (swap L K).toRingEquiv.toRingHom
  have eq : (x.comp e).comp (algebraMap S _) = (y.comp e).comp (algebraMap S _) := by
    apply RingHom.ext
    intro r
    change x (swap L K (algebraMap S _ r)) = y (swap L K (algebraMap S _ r))
    rw [AlgEquiv.commutes]
    exact DFunLike.congr_fun hx r
  have h := regularSpecialization_reesDifference L K (y.comp e) (x.comp e) _ rfl eq
    0 (by intros; simp) _ (show Ideal.span (p '' (I : Set R)) = K from hK)
  have h' := h (by
    rintro _ ⟨a, ha, rfl⟩
    have hp : p a ∈ K := hK ▸ Ideal.mem_map_of_mem p ha
    let z := mono L K (0,1) (p a) (by simpa using hp)
    let b := mono I J (1,0) a (by simpa using ha)
    have he : e z = φ b := by
      change swap L K z = _
      unfold z b
      rw [swap_mono]
      apply Subtype.ext
      ext d
      rw [coef, mono_val, mono_val]
      by_cases hd : (1,0) = d <;> simp [AddMonoidAlgebra.coeff_single, hd]
    exact ⟨z, mono_val _ _ _ _ _, by
      rw [RingHom.comp_apply, RingHom.comp_apply, he, AddMonoidHom.zero_apply]
      exact sub_eq_zero.mpr (DFunLike.congr_fun hy b)⟩)
  intro r hr z hz
  have h₀ := h' r hr (mono L K (0,1) r (by simpa using hr)) (mono_val _ _ _ _ _)
  have he : e (mono L K (0,1) r (by simpa using hr)) = z := by
    change swap L K _ = _
    rw [swap_mono]
    exact Subtype.ext ((mono_val _ _ _ _ _).trans hz.symm)
  rw [RingHom.comp_apply, RingHom.comp_apply, he, AddMonoidHom.zero_apply] at h₀
  exact sub_eq_zero.mp h₀

end HodgeAtoms.Stack
