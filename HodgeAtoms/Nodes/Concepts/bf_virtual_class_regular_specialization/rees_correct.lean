module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rees_difference

public section
namespace HodgeAtoms.Stack
open HodgeAtoms.doubleExtRees

/-- Prescribing the added normal coordinates allows a vertical tangent
correction of any lift, including one chosen before the correction. -/
theorem regularSpecialization_reesCorrect {R S F σ : Type} [CommRing R] [CommRing S] [CommRing F]
    (I J : Ideal R) (K L : Ideal S) (p : R →+* S)
    (φ : doubleExtRees I J →+* doubleExtRees K L)
    (coef : ∀ a d, (φ a).val.coeff d = p (a.val.coeff d))
    (c : σ → S) (hc : Ideal.span (p '' (J : Set R) ∪ Set.range c) = L)
    (t : doubleExtRees I J →+* F) (b : S →+* F)
    (lift : ∀ d : σ → F, ∃ w : doubleExtRees K L →+* F,
      w.comp φ = t ∧ w.comp (algebraMap S _) = b ∧
      ∀ i, ∃ z : doubleExtRees K L, z.val = AddMonoidAlgebra.single (0,1) (c i) ∧ w z = d i)
    (x : doubleExtRees K L →+* F) (hx : x.comp φ = t) (hb : x.comp (algebraMap S _) = b)
    (D : S →+ F) (hD : ∀ a r, r ∈ L → D (a * r) = b a * D r)
    (hd : ∀ a ∈ J, D (p a) = 0) :
    ∃ y : doubleExtRees K L →+* F, y.comp φ = t ∧ y.comp (algebraMap S _) = b ∧
      ∀ r ∈ L, ∀ z : doubleExtRees K L,
        z.val = AddMonoidAlgebra.single (0,1) r → y z - x z = D r := by
  obtain ⟨_, _, _, h⟩ := lift 0
  choose w hw _ using h
  obtain ⟨y, hy, he, hg⟩ := lift (fun i => D (c i) + x (w i))
  refine ⟨y, hy, he, regularSpecialization_reesDifference K L x y b hb he D hD _ hc ?_⟩
  rintro _ (⟨a, ha, rfl⟩ | ⟨i, rfl⟩)
  · let m := mono I J (0,1) a (by simpa using ha)
    refine ⟨φ m, ?_, ?_⟩
    · ext d
      rw [coef, show m.val = _ from mono_val _ _ _ _ _]
      by_cases eq : (0,1) = d <;> simp [AddMonoidAlgebra.coeff_single, eq]
    · rw [show y (φ m) = t m from DFunLike.congr_fun hy m,
        show x (φ m) = t m from DFunLike.congr_fun hx m, sub_self, hd a ha]
  · obtain ⟨z, hz, ez⟩ := hg i
    refine ⟨z, hz, ?_⟩
    rw [ez, show w i = z from Subtype.ext ((hw i).trans hz.symm), add_sub_cancel_right]

end HodgeAtoms.Stack
