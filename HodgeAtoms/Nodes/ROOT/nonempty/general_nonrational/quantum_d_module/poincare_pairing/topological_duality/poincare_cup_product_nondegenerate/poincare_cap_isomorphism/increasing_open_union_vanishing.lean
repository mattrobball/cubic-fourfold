module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.DirectedUnion
public import TauCeti.AlgebraicTopology.Singular.DirectedUnion

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace TopologicalSpace.Opens Topology
open AlgebraicTopology

namespace HodgeAtoms

/-- In any degree in which the compactly supported cohomology and ordinary singular homology
of the members of an increasing open cover vanish, the corresponding groups of the union vanish. -/
@[blueprint "increasing_open_union_vanishing"]
theorem increasingOpenUnionVanishing (X : TopCat.{0}) [T2Space X] (L : ModuleCat.{0} ℤ)
    (U : ℕ → Opens X) (hU : Monotone U) (hcov : ⨆ i, U i = ⊤) (j : ℕ) :
    let I := ModuleCat.of ℤ (ULift.{0} ℤ)
    let H := (singularHomologyFunctor (ModuleCat.{0} ℤ) j).obj L
    (∀ i, Subsingleton ((TopCat.of (U i)).compactSupportCohomology I ℤ L j)) →
    (∀ i, Subsingleton (H.obj (TopCat.of (U i)))) →
    Subsingleton (X.compactSupportCohomology I ℤ L j) ∧ Subsingleton (H.obj X) := by
  intro I H hc hh
  constructor
  · refine ⟨fun x y ↦ ?_⟩
    have hz (z : X.compactSupportCohomology I ℤ L j) : z = 0 := by
      obtain ⟨i, a, rfl⟩ :=
        TopCat.exists_compactSupportCohomologyExtend_eq_of_iSup_eq_top hU hcov z
      have ha : a = 0 := (hc i).elim a 0
      rw [ha, map_zero]
    exact (hz x).trans (hz y).symm
  · let c : Cocone (hU.functor ⋙ toTopCat X) :=
      { pt := X
        ι := { app i := (U i).inclusion' } }
    have hK (K : Set X) (hK : IsCompact K) : ∃ i, K ⊆ Set.range (c.ι.app i) := by
      obtain ⟨i, hi⟩ := Compacts.exists_subset_of_iSup_eq_top hU.directed_le hcov ⟨K, hK⟩
      exact ⟨i, fun x hx ↦ ⟨⟨x, hi hx⟩, rfl⟩⟩
    have hcolim := TauCeti.isColimitMapCoconeSingularHomology L j c
      (fun i ↦ (U i).isOpenEmbedding.isEmbedding) hK
    refine ⟨fun x y ↦ ?_⟩
    have hz (z : H.obj X) : z = 0 := by
      obtain ⟨i, a, rfl⟩ := Concrete.isColimit_exists_rep _ hcolim z
      have ha : a = 0 := (hh i).elim a 0
      rw [ha]
      exact map_zero _
    exact (hz x).trans (hz y).symm

end HodgeAtoms
