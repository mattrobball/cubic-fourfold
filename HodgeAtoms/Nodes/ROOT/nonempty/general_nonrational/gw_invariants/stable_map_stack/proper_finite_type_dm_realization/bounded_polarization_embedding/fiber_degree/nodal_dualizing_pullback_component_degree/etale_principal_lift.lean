module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import TauCeti.RingTheory.Smooth.Lifting

public section

open TensorProduct

namespace HodgeAtoms

universe u

/-- An étale algebra `T` over a quotient `N = A/(t₀)` by a nonzerodivisor lifts to an étale
`A`-algebra `E` with `T = E/(t₀)`, and `t₀` stays a nonzerodivisor in `E`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.etale_principal_lift"]
theorem exists_etale_principal_lift {A N T : Type u} [CommRing A] [CommRing N] [CommRing T]
    [Algebra A N] [Algebra N T] [Algebra.Etale N T]
    (hsurj : Function.Surjective (algebraMap A N)) (t₀ : A) (ht₀ : IsSMulRegular A t₀)
    (hker : RingHom.ker (algebraMap A N) = Ideal.span {t₀}) :
    ∃ (E : Type u) (_ : CommRing E) (_ : Algebra A E) (π : E →+* T),
      Algebra.Etale A E ∧ Function.Surjective π ∧
      (∀ a : A, π (algebraMap A E a) = algebraMap N T (algebraMap A N a)) ∧
      RingHom.ker π = Ideal.span {algebraMap A E t₀} ∧
      IsSMulRegular E (algebraMap A E t₀) := by
  obtain ⟨E, _, _, hE, ⟨eq⟩⟩ :=
    Algebra.Etale.exists_tensorProduct_algEquiv_of_surjective A N T hsurj
  let ir : E →ₐ[A] N ⊗[A] E := Algebra.TensorProduct.includeRight
  let π : E →+* T := (eq : N ⊗[A] E →+* T).comp ir.toRingHom
  have hirA : ∀ a : A, ir (algebraMap A E a) =
      algebraMap N (N ⊗[A] E) (algebraMap A N a) := fun a => by
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply A N (N ⊗[A] E)]
  have hπA : ∀ a : A, π (algebraMap A E a) = algebraMap N T (algebraMap A N a) := by
    intro a
    change eq (ir (algebraMap A E a)) = _
    rw [hirA, AlgEquiv.commutes]
  have hflat : Module.Flat A E := inferInstance
  refine ⟨E, inferInstance, inferInstance, π, hE,
    eq.surjective.comp (Algebra.TensorProduct.includeRight_surjective E hsurj), hπA, ?_,
    ht₀.of_flat⟩
  apply le_antisymm
  · intro x hx
    have hx0 : ir x = 0 := eq.injective (by rw [map_zero]; exact hx)
    let μ : A ⊗[A] E →ₐ[A] E :=
      Algebra.TensorProduct.lift (Algebra.ofId A E) (AlgHom.id A E) fun _ _ => .all _ _
    let mkA : A →ₐ[A] N := Algebra.ofId A N
    have hmem : (1 : A) ⊗ₜ[A] x ∈
        RingHom.ker (Algebra.TensorProduct.map mkA (AlgHom.id A E)) := by
      rw [RingHom.mem_ker, Algebra.TensorProduct.map_tmul, map_one]
      exact hx0
    rw [Algebra.TensorProduct.rTensor_ker mkA hsurj] at hmem
    have hμ := Ideal.mem_map_of_mem μ.toRingHom hmem
    have hx' : μ.toRingHom ((1 : A) ⊗ₜ[A] x) = x := by simp [μ]
    rw [hx'] at hμ
    refine (Ideal.map_le_iff_le_comap.mpr (Ideal.map_le_iff_le_comap.mpr ?_)) hμ
    intro a ha
    have ha' : a ∈ Ideal.span {t₀} := hker ▸ (show a ∈ RingHom.ker (algebraMap A N) from ha)
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha'
    have hval : μ.toRingHom ((Algebra.TensorProduct.includeLeft : A →ₐ[A] A ⊗[A] E) (c * t₀)) =
        algebraMap A E (c * t₀) := by simp [μ, Algebra.ofId_apply]
    refine Ideal.mem_comap.2 (Ideal.mem_comap.2 ?_)
    rw [hval, map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, hπA]
    have h0 : t₀ ∈ RingHom.ker (algebraMap A N) := hker ▸ Ideal.mem_span_singleton_self t₀
    rw [show algebraMap A N t₀ = 0 from h0, map_zero]

end HodgeAtoms
