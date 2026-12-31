module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.axis_generic
import StacksFrontier.AlgebraicGeometry.Chow.PointClosureHeightOneCorrespondence
import StacksFrontier.AlgebraicGeometry.ChowQcqs.Basic
import StacksFrontier.AlgebraicGeometry.Chow.AffineBundleInjective.AffineLineFibreStalk
import TauCeti.Topology.Sober

public section

open AlgebraicGeometry CategoryTheory Order TopologicalSpace

namespace HodgeAtoms.Stack

/-- A point of the iterated affine fibre in ambient codimension two
is generic. The first specialization to the axis leaves the other
parameter invertible, so the second is immediate. -/
theorem regularSpecialization_coneGeneric {B C D : CommRingCat.{0}} [IsNoetherianRing B]
    (φ : B ⟶ C) [IsClosedImmersion (Spec.map φ)] (surj : Function.Surjective φ.hom)
    (a b : B) (hb : φ b = 0) (hb' : b ∈ nonZeroDivisors B) (ha : φ a ∈ nonZeroDivisors C)
    (ht : ∀ f : B, φ f = 0 → ∃ n : ℕ, a ^ n * f ∈ Ideal.span {b})
    (ψ : C ⟶ D) [IsClosedImmersion (Spec.map ψ)] (hk : ψ (φ a) = 0)
    (d : Spec D) (hd : coheight (Spec.map φ (Spec.map ψ d)) = 2) :
    d ∈ genericPoints (Spec D) := by
  let i := Spec.map φ
  let j := Spec.map ψ
  apply TauCeti.mem_genericPoints_iff.mpr
  intro w hw
  have h := hw.map j.continuous
  obtain ⟨r, hr⟩ := Stacks.AlgebraicGeometry.exists_genericPoints_specializes (j w)
  obtain ⟨ur, cr⟩ := regularSpecialization_axisGeneric φ surj a b hb hb' ha ht r.val r.property
  have st := Stacks.Chow.isImmediateSpecialization_of_coheight_eq_one_of_coheight_eq_two
    hd cr ((hr.trans h).map i.continuous)
  rcases st.2.2 (i (j w)) (hr.map i.continuous) (h.map i.continuous) with e | e
  · have hnot := (Stacks.Chow.isUnit_germ_ΓSpecIso_inv_iff (i r.val) a).mp ur
    rw [← e] at hnot
    exact (hnot (show ψ (φ a) ∈ w.asIdeal by rw [hk]; exact Ideal.zero_mem _)).elim
  · exact j.isClosedEmbedding.injective (i.isClosedEmbedding.injective e)

end HodgeAtoms.Stack
