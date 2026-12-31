module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Product
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import StacksFrontier.AlgebraicGeometry.Chow.InfinityCentreResidualDivisor

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Near a marking the other marking ideals restrict to the unit ideal. -/
theorem exists_open_prod_marking_eq {S : Scheme.{u}} {n : ℕ}
    (P : PointedPrestableFamily S n) (i : Fin n) {x : P.total}
    (hi : x ∈ Set.range (P.marking i)) :
    ∃ V : P.total.Opens, x ∈ V ∧
      (∏ j, (P.marking j).ker).comap V.ι = (P.marking i).ker.comap V.ι := by
  let K := ∏ j : {j : Fin n // j ≠ i}, (P.marking j.val).ker
  let V : P.total.Opens := K.support.compl
  have hK : (K.support : Set P.total) =
      ⋃ j : {j : Fin n // j ≠ i}, ((P.marking j.val).ker.support : Set P.total) :=
    Scheme.IdealSheafData.coe_support_prod _
  have hs : x ∈ V := by
    change x ∉ (K.support : Set P.total)
    rw [hK]
    intro hm
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hm
    rw [Scheme.Hom.support_ker, (P.marking j.val).isClosedEmbedding.isClosed_range.closure_eq] at hj
    exact Set.disjoint_left.mp (P.pairwise_disjoint_range j.property) hj hi
  refine ⟨V, hs, ?_⟩
  rw [Scheme.IdealSheafData.comap_prod]
  refine Finset.prod_eq_single_of_mem i (Finset.mem_univ _) ?_
  intro j _ hji
  rw [Scheme.IdealSheafData.one_eq_top]
  apply Stacks.AlgebraicGeometry.Scheme.IdealSheafData.comap_ι_eq_top_of_le_support_compl
  intro y hx hxj
  apply (show y ∉ (K.support : Set P.total) from hx)
  rw [hK]
  exact Set.mem_iUnion.mpr ⟨⟨j, hji⟩, hxj⟩

end HodgeAtoms.Stack
