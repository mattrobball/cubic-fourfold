module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.finite_descent
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.GenericPointGeneralizing
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.EmbeddingOverPoint
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.EffectiveSupportClosed

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Order TopologicalSpace
open _root_.AlgebraicGeometry
namespace HodgeAtoms.Stack
open scoped Classical

/-- For a proper closed locus saturated along the auxiliary fibres,
ambient divisors lie over generic fibre points. Their image is the
dimension d+1 part of the locus, and dimension d lifts have codimension two. -/
theorem regularSpecialization_axisHeight {Y T V U : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral Y] (l : T ⟶ Y) [AlgebraicGeometry.IsClosedImmersion l]
    (i : T ⟶ V) [AlgebraicGeometry.IsClosedImmersion i] (q : V ⟶ U)
    [GeometricallyIntegral q] (hproper : genericPoint Y ∉ Set.range l)
    (B : U → Prop) (hs : ∀ x : V, x ∈ Set.range i ↔ B (q x))
    (h : U → ℕ∞) (d : ℕ)
    (hd : ∀ z : T, q.asFiber (i z) ∈ genericPoints (q.fiber (q (i z))) →
      coheight (l z) + h (q (i z)) = (d : ℕ∞) + 2)
    (A : Finset V) (e : {z : T // coheight (l z) = 1} ≃ A)
    (he : ∀ z, (e z).val = i z.val) :
    (∀ z : A, q.asFiber z.val ∈ genericPoints (q.fiber (q z.val))) ∧
    (∀ y : U, y ∈ A.image q ↔ B y ∧ h y = (d : ℕ∞) + 1) ∧
    ∀ x : V, q.asFiber x ∈ genericPoints (q.fiber (q x)) → h (q x) = d →
      ∀ z, i z = x → coheight (l z) = 2 := by
  have gen (a : A) : q.asFiber a.val ∈ genericPoints (q.fiber (q a.val)) := by
    obtain ⟨z, rfl⟩ := e.surjective a
    rw [he]
    apply (Stacks.AlgebraicGeometry.mem_genericPoints_asFiber_iff q _).mpr
    intro w hw hq
    have hm : w ∈ Set.range i := (hs w).mpr (hq.symm ▸ (hs _).mp (Set.mem_range_self z.val))
    obtain ⟨t, rfl⟩ := hm
    have ht : t ⤳ z.val := i.isClosedEmbedding.isInducing.specializes_iff.mp hw
    have le : l z.val ≤ l t := ht.map l.continuous
    by_contra hn
    have lt : l z.val < l t := lt_of_le_not_ge le fun ha =>
      hn (congrArg i (l.isClosedEmbedding.injective (Specializes.antisymm le ha).eq))
    have hlt := coheight_strictAnti lt (lt_of_le_of_lt (coheight_anti lt.le)
      (by simp [z.property]))
    rw [z.property] at hlt
    have hmax : IsMax (l t) := coheight_eq_zero.mp (Order.lt_one_iff.mp hlt)
    exact hproper ⟨t, (Specializes.antisymm (hmax (genericPoint_specializes _))
      (genericPoint_specializes _)).eq⟩
  refine ⟨gen, ?_, ?_⟩
  · intro y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨z, hz⟩ := e.surjective ⟨x, hx⟩
      have ex : x = i z.val := (congrArg Subtype.val hz).symm.trans (he z)
      have gx := gen ⟨x,hx⟩
      change q.asFiber x ∈ genericPoints (q.fiber (q x)) at gx
      rw [ex] at gx ⊢
      refine ⟨(hs _).mp (Set.mem_range_self _), ?_⟩
      have eq := hd z.val gx
      rw [z.property, add_comm] at eq
      exact ENat.add_left_injective_of_ne_top (by simp : (1 : ℕ∞) ≠ ⊤)
        (eq.trans (by dsimp only; rw [add_assoc]; rfl))
    · rintro ⟨by', hy⟩
      let x := q.fiberι y (genericPoint (q.fiber y))
      have hx : q x = y := Stacks.Chow.fiberι_apply_base q y _
      obtain ⟨z, ez⟩ := (hs x).mpr (hx.symm ▸ by')
      have eg : q (i z) = y := (congrArg q ez).trans hx
      have lift : ∀ (u : U), q (i z) = u → i z = q.fiberι u (genericPoint (q.fiber u)) →
          q.asFiber (i z) ∈ genericPoints (q.fiber (q (i z))) := by
        rintro _ rfl eq
        rw [genericPoints_eq_singleton, Set.mem_singleton_iff]
        apply (Stacks.AlgebraicGeometry.Scheme.Hom.isEmbedding_fiberι_and_pullbackSnd_fromSpecStalk
          q _).1.injective
        rw [Scheme.Hom.fiberι_asFiber]
        exact eq
      have eq := hd z (lift y eg ez)
      rw [eg, hy] at eq
      have hc : coheight (l z) = 1 := by
        apply ENat.add_left_injective_of_ne_top (by simp : (d : ℕ∞) + 1 ≠ ⊤)
        exact eq.trans (by dsimp only; rw [add_comm 1, add_assoc]; rfl)
      exact Finset.mem_image.mpr ⟨_, (e ⟨z,hc⟩).property, (congrArg q (he _)).trans eg⟩
  · rintro _ hx hq z rfl
    have eq := hd z hx
    rw [hq, add_comm] at eq
    exact ENat.add_right_injective_of_ne_top (ENat.natCast_ne_top d) eq

end HodgeAtoms.Stack
