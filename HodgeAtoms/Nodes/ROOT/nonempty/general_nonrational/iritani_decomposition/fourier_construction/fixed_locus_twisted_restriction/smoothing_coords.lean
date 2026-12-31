module

public import TauCeti.RingTheory.Node.Flat
import TauCeti.RingTheory.MvPolynomial.RegularSequence
import TauCeti.Algebra.Module.Submodule.Pointwise
import Mathlib.RingTheory.Regular.Flat

public section
open TauCeti NodeAlgebra MvPolynomial RingTheory.Sequence
namespace HodgeAtoms

/-- On a flat refinement of a nodal chart with regular smoothing parameter,
the two coordinates form a weakly regular sequence. -/
theorem bigJFixed_smoothing_coords {R : Type*} [CommRing R] (t : R) (ht : IsSMulRegular R t)
    (B : Type*) [CommRing B] [Algebra (NodeAlgebra R t) B] [Module.Flat (NodeAlgebra R t) B] :
    let f := algebraMap (NodeAlgebra R t) B
    IsSMulRegular B (f (coord t 0)) ∧
    IsSMulRegular (B ⧸ Ideal.span {f (coord t 0)}) (f (coord t 1)) := by
  have hreg : IsSMulRegular (NodeAlgebra R t) (coord t 0 * coord t 1) := by
    rw [coord_zero_mul_coord_one]
    exact ht.of_flat
  have hy := MvPolynomial.isSMulRegular_X_quotient_map_C_sup_span_X_image
    (Ideal.span {t}) ({0} : Set (Fin 2)) (i := 1) (by decide)
  rw [Ideal.map_span, Set.image_singleton, Set.image_singleton, sup_comm,
    ← Ideal.span_insert] at hy
  let F := (NodeAlgebra.mk t).toRingHom
  have hF (i : Fin 2) : F (X i) = coord t i := mk_X t i
  have hc : Ideal.comap F (Ideal.span {coord t 0}) =
      Ideal.span {X 0, C t} := by
    have he := Ideal.comap_map_of_surjective F (mk_surjective t) (Ideal.span {X 0})
    rw [Ideal.map_span, Set.image_singleton, hF] at he
    change Ideal.comap F (Ideal.span {coord t 0}) =
      Ideal.span {X 0} ⊔ RingHom.ker (NodeAlgebra.mk t).toRingHom at he
    rw [he, AlgHom.toRingHom_eq_coe, ker_mk, ← Ideal.span_insert,
      ← neg_sub (C t), Ideal.span_pair_neg, Ideal.span_pair_sub_left_mul]
  have h : IsWeaklyRegular (NodeAlgebra R t) [coord t 0, coord t 1] := by
    rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff]
    refine ⟨(IsSMulRegular.mul_iff.mp hreg).1, ?_⟩
    unfold QuotSMulTop
    rw [Submodule.smul_top_eq_span_singleton, isSMulRegular_quotient_iff_mem_of_smul_mem]
    intro z hz
    obtain ⟨w,rfl⟩ := mk_surjective t z
    change w ∈ Ideal.comap F (Ideal.span {coord t 0})
    rw [hc]
    apply (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mp hy
    rw [← hc, Ideal.mem_comap, smul_eq_mul, map_mul, hF]
    exact hz
  have hb : IsWeaklyRegular B _ := h.of_flat (S := B)
  rw [List.map_cons, List.map_singleton, isWeaklyRegular_cons_iff,
    isWeaklyRegular_singleton_iff] at hb
  unfold QuotSMulTop at hb
  rw [Submodule.smul_top_eq_span_singleton] at hb
  exact hb

end HodgeAtoms
