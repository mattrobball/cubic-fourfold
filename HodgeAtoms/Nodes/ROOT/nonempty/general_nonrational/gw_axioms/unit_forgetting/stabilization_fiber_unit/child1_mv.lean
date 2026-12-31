module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
import TauCeti.AlgebraicGeometry.Cohomology.MayerVietoris
import Oka.Topology.Sheaves.Cohomology.Dimension

public section

open CategoryTheory AlgebraicGeometry Limits Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- Cohomology in degree one over an open `U` of a scheme vanishes when the opens of a
finite pairwise disjoint open cover have vanishing degree-one cohomology over `U`: the
cover is built up one piece at a time by Mayer--Vietoris, the intersections of distinct
pieces being empty. -/
theorem subsingleton_cohomologyOn_one_of_disjoint_cover
    {X : Scheme.{0}} (M : X.Modules) {ι : Type} [Finite ι]
    (P : ι → X.Opens) (hdisj : ∀ i j : ι, i ≠ j → Disjoint (P i) (P j))
    (hcover : ⨆ i, P i = ⊤)
    (U : X.Opens)
    (hpiece : ∀ i, Subsingleton (Scheme.Modules.cohomologyOn M 1 (U ⊓ P i))) :
    Subsingleton (Scheme.Modules.cohomologyOn M 1 U) := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  have key : ∀ S : Finset ι, Subsingleton
      (Scheme.Modules.cohomologyOn M 1 (U ⊓ ⨆ i ∈ S, P i)) := by
    intro S
    induction S using Finset.induction with
    | empty =>
      have hbot : (⨆ i ∈ (∅ : Finset ι), P i) = ⊥ := by simp
      rw [hbot, inf_bot_eq]
      exact TopCat.Sheaf.subsingleton_H'_bot _ 1
    | insert a S ha IH =>
      have hunion : (⨆ i ∈ insert a S, P i) = P a ⊔ ⨆ i ∈ S, P i :=
        Finset.iSup_insert a S P
      have hEq : U ⊓ ⨆ i ∈ insert a S, P i =
          (U ⊓ P a) ⊔ (U ⊓ ⨆ i ∈ S, P i) := by
        rw [hunion, inf_sup_left]
      rw [hEq, sup_comm]
      refine Scheme.Modules.subsingleton_cohomologyOn_sup_succ M 0 ?_ IH (hpiece a)
      have hInterEq : (U ⊓ ⨆ i ∈ S, P i) ⊓ (U ⊓ P a) = ⊥ := by
        ext x
        constructor
        · intro hx
          obtain ⟨⟨-, hxS⟩, ⟨-, hxa⟩⟩ := hx
          simp only [TopologicalSpace.Opens.coe_iSup, Set.mem_iUnion] at hxS
          obtain ⟨i, hiS, hxi⟩ := hxS
          have hne : i ≠ a := fun h => ha (h.symm ▸ hiS)
          have hle := disjoint_iff_inf_le.mp (hdisj i a hne)
          exact hle ⟨hxi, hxa⟩
        · intro hx
          simp at hx
      rw [hInterEq]
      exact TopCat.Sheaf.subsingleton_H'_bot _ 0
  have huniv : (⨆ i ∈ Finset.univ, P i) = ⊤ := by
    have h : (⨆ i ∈ Finset.univ, P i) = ⨆ i, P i := by simp
    rw [h, hcover]
  have := key Finset.univ
  rwa [huniv, inf_top_eq] at this

end HodgeAtoms
