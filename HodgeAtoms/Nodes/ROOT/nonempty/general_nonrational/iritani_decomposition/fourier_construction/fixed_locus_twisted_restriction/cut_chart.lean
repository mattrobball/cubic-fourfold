module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.Node.Basic
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import TauCeti.RingTheory.Node.BranchSequence
import Hironaka.Scheme.BlowUp.FlatColon
import StacksFrontier.RingTheory.FibreProduct.CompatibleTuples
import StacksFrontier.AlgebraicGeometry.Pushout.SchemePushout

public section

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.NodeAlgebra

namespace HodgeAtoms

/-- On any flat chart of a persistent split node the two branch quotients
recover the chart by pushout along their intersection. -/
theorem bigJFixed_cut_chart (R : Type*) [CommRing R]
    (B : Type*) [CommRing B] [Algebra (NodeAlgebra R 0) B] [Module.Flat (NodeAlgebra R 0) B] :
    let I := Ideal.span {algebraMap (NodeAlgebra R 0) B (coord (0 : R) 0)}
    let J := Ideal.span {algebraMap (NodeAlgebra R 0) B (coord (0 : R) 1)}
    let p := CommRingCat.ofHom (Ideal.Quotient.factor (le_sup_left : I ≤ I ⊔ J))
    let q := CommRingCat.ofHom (Ideal.Quotient.factor (le_sup_right : J ≤ I ⊔ J))
    let i := CommRingCat.ofHom (Ideal.Quotient.mk I)
    let j := CommRingCat.ofHom (Ideal.Quotient.mk J)
    IsPullback i j p q ∧ IsPushout (Spec.map p) (Spec.map q) (Spec.map i) (Spec.map j) := by
  intro I J p q i j
  have hxy : Ideal.span {coord (0 : R) 0} ⊓ Ideal.span {coord (0 : R) 1} =
      (⊥ : Ideal (NodeAlgebra R 0)) := by
    apply eq_bot_iff.mpr
    intro z hz
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hz.1
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hz.2
    rw [Ideal.mem_bot]
    apply branchMap_injective R
    apply Prod.ext
    · rw [hv, map_mul, branchMap_coord_one, map_zero]
      simp
    · rw [hu, map_mul, branchMap_coord_zero, map_zero]
      simp
  have hIJ : I ⊓ J = ⊥ := by
    have h := congrArg (Ideal.map (algebraMap (NodeAlgebra R 0) B)) hxy
    simpa only [Ideal.map_inf_of_flat, Ideal.map_span, Set.image_singleton, Ideal.map_bot] using h
  have hpb : IsPullback i j p q := by
    apply Stacks.CommRingCat.isPullback_of_bijective
    · ext z
      simp
    · intro x y hx hy
      have h : x - y ∈ I ⊓ J := ⟨Ideal.Quotient.eq.mp hx, Ideal.Quotient.eq.mp hy⟩
      rw [hIJ, Ideal.mem_bot, sub_eq_zero] at h
      exact h
    · intro r t h
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective t
      rw [Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, Ideal.Quotient.eq] at h
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp h
      refine ⟨x - u, Ideal.Quotient.eq.mpr ?_, Ideal.Quotient.eq.mpr ?_⟩
      · rw [sub_right_comm, sub_self, zero_sub]
        exact I.neg_mem hu
      · rw [sub_right_comm, ← huv, add_sub_cancel_left]
        exact hv
  exact ⟨hpb, Stacks.Pushout.isPushout_spec_map_of_isPullback_of_surjective p q j i
    hpb.flip (Ideal.Quotient.factor_surjective le_sup_left)⟩

end HodgeAtoms
