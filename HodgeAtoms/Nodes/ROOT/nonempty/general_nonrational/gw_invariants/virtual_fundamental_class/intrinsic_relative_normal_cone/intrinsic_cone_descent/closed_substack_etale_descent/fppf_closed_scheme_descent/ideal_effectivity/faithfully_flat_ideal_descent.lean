module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

public section

universe u

open scoped TensorProduct

/-- Faithfully flat descent recovers an ideal from its descent condition. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.fppf_closed_scheme_descent.ideal_effectivity.faithfully_flat_ideal_descent"]
theorem faithfully_flat_ideal_descent {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [Module.FaithfullyFlat R S] (I : Ideal S)
    (h : I.map (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] S) =
      I.map (Algebra.TensorProduct.includeRight : S →ₐ[R] S ⊗[R] S)) :
    (I.comap (algebraMap R S)).map (algebraMap R S) = I := by
  let f : R →ₗ[R] S ⧸ I :=
    (I.mkQ.restrictScalars R).comp (Algebra.linearMap R S)
  have hf := Module.Flat.lTensor_exact S f.exact_subtype_ker_map
  refine le_antisymm Ideal.map_comap_le ?_
  intro x hx
  have hx' : x ⊗ₜ[R] (1 : S) ∈
      LinearMap.range ((I.restrictScalars R).subtype.lTensor S) := by
    rw [← Ideal.map_includeRight_eq]
    change x ⊗ₜ[R] (1 : S) ∈ I.map Algebra.TensorProduct.includeRight
    rw [← h]
    exact Ideal.mem_map_of_mem Algebra.TensorProduct.includeLeft hx
  obtain ⟨y, hy⟩ := hx'
  have hzero : (I.mkQ.restrictScalars R).lTensor S (x ⊗ₜ[R] (1 : S)) = 0 := by
    rw [← hy, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    have hcomp : (I.mkQ.restrictScalars R).comp (I.restrictScalars R).subtype = 0 := by
      ext a
      exact (Submodule.Quotient.mk_eq_zero I).mpr a.property
    rw [hcomp, LinearMap.lTensor_zero, LinearMap.zero_apply]
  have hfx : f.lTensor S (x ⊗ₜ[R] (1 : R)) = 0 := by
    simpa [f] using hzero
  have hxker : x ⊗ₜ[R] (1 : R) ∈ LinearMap.ker (f.lTensor S) := hfx
  rw [hf.linearMap_ker_eq] at hxker
  obtain ⟨z, hz⟩ := hxker
  have hm : ∀ z : S ⊗[R] LinearMap.ker f,
      TensorProduct.rid R S (f.ker.subtype.lTensor S z) ∈
        (I.comap (algebraMap R S)).map (algebraMap R S) := by
    intro z
    induction z with
    | tmul s r =>
      simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
      have hr : algebraMap R S (r : R) ∈ I := by
        apply (Submodule.Quotient.mk_eq_zero I).mp
        exact r.property
      have hr' := Ideal.mem_map_of_mem (algebraMap R S)
        (show (r : R) ∈ I.comap (algebraMap R S) from hr)
      simpa [Algebra.smul_def, mul_comm] using
        Ideal.mul_mem_left ((I.comap (algebraMap R S)).map (algebraMap R S)) s hr'
    | add a b ha hb =>
      simpa only [map_add] using
        ((I.comap (algebraMap R S)).map (algebraMap R S)).add_mem ha hb
  simpa [hz] using hm z
