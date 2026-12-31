module

public import HodgeAtoms.Nodes.Concepts.vistoli_affine_cone_boundary.DoubleReesBasic

public section
namespace HodgeAtoms.Stack

/-- To check the tangent correction on all normal symbols, it suffices
to check the chosen generators of the ideal. -/
theorem regularSpecialization_reesDifference {R F : Type} [CommRing R] [CommRing F]
    (I J : Ideal R) (x y : doubleExtRees I J →+* F) (b : R →+* F)
    (hx : x.comp (algebraMap R _) = b) (hy : y.comp (algebraMap R _) = b)
    (D : R →+ F) (hD : ∀ a r, r ∈ J → D (a * r) = b a * D r)
    (S : Set R) (hS : Ideal.span S = J)
    (gen : ∀ r ∈ S, ∃ z : doubleExtRees I J,
      z.val = AddMonoidAlgebra.single (0,1) r ∧ y z - x z = D r) :
    ∀ r ∈ J, ∀ z : doubleExtRees I J,
      z.val = AddMonoidAlgebra.single (0,1) r → y z - x z = D r := by
  let M : Ideal R := {
    carrier := {r | r ∈ J ∧ ∃ z : doubleExtRees I J,
      z.val = AddMonoidAlgebra.single (0,1) r ∧ y z - x z = D r}
    zero_mem' := ⟨J.zero_mem, 0, by simp, by simp⟩
    add_mem' := by
      rintro a c ⟨ha, u, hu, eu⟩ ⟨hc, v, hv, ev⟩
      refine ⟨J.add_mem ha hc, u + v, ?_, ?_⟩
      · rw [Subalgebra.coe_add, hu, hv, AddMonoidAlgebra.single_add]
      · rw [map_add, map_add, map_add, ← eu, ← ev]
        abel
    smul_mem' := by
      rintro a r ⟨hr, u, hu, eu⟩
      refine ⟨J.smul_mem a hr, algebraMap R _ a * u, ?_, ?_⟩
      · rw [Subalgebra.coe_mul, hu]
        change AddMonoidAlgebra.single 0 a * AddMonoidAlgebra.single (0,1) r =
          AddMonoidAlgebra.single (0,1) (a * r)
        rw [AddMonoidAlgebra.single_mul_single, zero_add]
      · rw [smul_eq_mul, map_mul, map_mul, hD a r hr, ← eu, mul_sub,
          show y (algebraMap R _ a) = b a from DFunLike.congr_fun hy a,
          show x (algebraMap R _ a) = b a from DFunLike.congr_fun hx a] }
  have h : J ≤ M := by
    rw [← hS]
    exact Ideal.span_le.mpr fun r hr =>
      ⟨hS ▸ (Ideal.subset_span hr : r ∈ Ideal.span S), gen r hr⟩
  intro r hr z hz
  obtain ⟨_, w, hw, ew⟩ := h hr
  rw [show z = w from Subtype.ext (hz.trans hw.symm)]
  exact ew

end HodgeAtoms.Stack
