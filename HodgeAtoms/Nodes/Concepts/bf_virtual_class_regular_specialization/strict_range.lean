module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.strict_select
import StacksFrontier.AlgebraicGeometry.Properties.Dimension

public section

open AlgebraicGeometry CategoryTheory Order TopologicalSpace

namespace HodgeAtoms.Stack

/-- On the open where the other parameter is invertible, a strict
divisor is the parameter fibre. Its ambient codimension-one points
are generic, even if the closed model has embedded components. -/
theorem regularSpecialization_strictRange {Y A : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y]
    (i : A ⟶ Y) [IsClosedImmersion i] (a b : ∀ y : Y, Y.presheaf.stalk y)
    (hproper : genericPoint Y ∉ Set.range i)
    (hgen : ∀ z ∈ genericPoints A, IsUnit (a (i z)))
    (hopen : ∀ y, IsUnit (a y) → (y ∈ Set.range i ↔ ¬ IsUnit (b y)))
    (w : Y) :
    let I := {z : A // z ∈ genericPoints A ∧ coheight (i z) = 1 ∧ w ∈ closure {i z}}
    ∀ y, y ∈ Set.range (fun z : I => i z.val) ↔
      coheight y = 1 ∧ IsUnit (a y) ∧ ¬ IsUnit (b y) ∧ w ∈ closure {y} := by
  intro I y
  constructor
  · rintro ⟨z, rfl⟩
    have hu := hgen z.val z.property.1
    exact ⟨z.property.2.1, hu, (hopen _ hu).mp ⟨z.val, rfl⟩, z.property.2.2⟩
  rintro ⟨hc, ha, hb, hw⟩
  obtain ⟨z, rfl⟩ := (hopen _ ha).mpr hb
  refine ⟨⟨z, (Stacks.AlgebraicGeometry.mem_genericPoints_iff_isMax A z).mpr ?_, hc, hw⟩, rfl⟩
  intro t ht
  by_contra hn
  have le : i z ≤ i t := Specializes.map ht i.continuous
  have lt : i z < i t := by
    refine lt_of_le_not_ge le fun h => hn ?_
    rw [i.isClosedEmbedding.injective (Specializes.antisymm h le).eq]
  have hlt := coheight_strictAnti lt (lt_of_le_of_lt (coheight_anti lt.le) (by simp [hc]))
  rw [hc] at hlt
  have hm : IsMax (i t) := coheight_eq_zero.mp (Order.lt_one_iff.mp hlt)
  exact hproper ⟨t, (Specializes.antisymm (hm (genericPoint_specializes _)) (genericPoint_specializes _)).eq⟩

end HodgeAtoms.Stack
