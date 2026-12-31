module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.formula.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.unfold.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_class
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory

namespace HodgeAtoms

/-- Additivity of the virtual descendant cycle dimension over a splitting of the homology
class and a subset of the markings: the sum of the cycle dimensions of the two factors
equals the cycle dimension of the total class plus `dim Y`. -/
theorem trr_descendantCycleDim_add
    (Y : SmoothProjectiveComplexVariety)
    (β β₁ : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (s : ℕ) (k l m : ℕ) (p : Fin s → ℕ) (I : Finset (Fin s)) :
    descendantCycleDim Y (I.card + 2)
        (Fin.snoc (α := fun _ => ℕ) (Fin.cons k (fun t => p (I.orderEmbOfFin rfl t))) 0) β₁ +
      descendantCycleDim Y (Iᶜ.card + 3)
        (Fin.cons 0 (Fin.cons l (Fin.cons m (fun t => p (Iᶜ.orderEmbOfFin rfl t))))) (β - β₁) =
    descendantCycleDim Y (s + 3)
        (Fin.cons (k + 1) (Fin.cons l (Fin.cons m p))) β +
      (TopologicalSpace.dim Y.over.left : ℤ) := by
  rw [descendantCycleDim_eq, descendantCycleDim_eq, descendantCycleDim_eq]
  dsimp only
  have hsum1 :
      (∑ i : Fin (I.card + 2),
        (((Fin.snoc (α := fun _ => ℕ)
            (Fin.cons k (fun t => p (I.orderEmbOfFin rfl t))) 0) i : ℕ) : ℤ))
        = (k : ℤ) + ∑ t : Fin I.card, (p (I.orderEmbOfFin rfl t) : ℤ) := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Nat.cast_zero, add_zero]
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
  have hsum2 :
      (∑ i : Fin (Iᶜ.card + 3),
        (((Fin.cons (α := fun _ => ℕ) 0 (Fin.cons (α := fun _ => ℕ) l
            (Fin.cons (α := fun _ => ℕ) m
              (fun t => p (Iᶜ.orderEmbOfFin rfl t))))) i : ℕ) : ℤ))
        = (l : ℤ) + (m : ℤ) +
            ∑ t : Fin Iᶜ.card, (p (Iᶜ.orderEmbOfFin rfl t) : ℤ) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Nat.cast_zero, zero_add]
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    ring
  have hsum3 :
      (∑ i : Fin (s + 3),
        (((Fin.cons (α := fun _ => ℕ) (k + 1) (Fin.cons (α := fun _ => ℕ) l
            (Fin.cons (α := fun _ => ℕ) m p))) i : ℕ) : ℤ))
        = ((k : ℤ) + 1) + (l : ℤ) + (m : ℤ) + ∑ i : Fin s, (p i : ℤ) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    push_cast
    ring
  have hsumI :
      (∑ i ∈ I, (p i : ℤ)) =
        ∑ t : Fin I.card, (p (I.orderEmbOfFin rfl t) : ℤ) := by
    have h := Finset.sum_map (Finset.univ : Finset (Fin I.card))
      (I.orderEmbOfFin rfl).toEmbedding (fun i : Fin s => (p i : ℤ))
    rw [Finset.map_orderEmbOfFin_univ I rfl] at h
    exact h
  have hsumJ :
      (∑ i ∈ Iᶜ, (p i : ℤ)) =
        ∑ t : Fin Iᶜ.card, (p (Iᶜ.orderEmbOfFin rfl t) : ℤ) := by
    have h := Finset.sum_map (Finset.univ : Finset (Fin Iᶜ.card))
      (Iᶜ.orderEmbOfFin rfl).toEmbedding (fun i : Fin s => (p i : ℤ))
    rw [Finset.map_orderEmbOfFin_univ Iᶜ rfl] at h
    exact h
  have hsplit_sum :
      (∑ i : Fin s, (p i : ℤ)) =
        (∑ t : Fin I.card, (p (I.orderEmbOfFin rfl t) : ℤ)) +
        (∑ t : Fin Iᶜ.card, (p (Iᶜ.orderEmbOfFin rfl t) : ℤ)) := by
    have h := Finset.sum_add_sum_compl I (fun i : Fin s => (p i : ℤ))
    rw [hsumI, hsumJ] at h
    exact h.symm
  have hcard : I.card + Iᶜ.card = s := by
    simp
  haveI : SmoothOfRelativeDimension
      (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose Y.structureMap :=
    (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose_spec
  have hdim :
      (TopologicalSpace.dim Y.over.left : ℤ) =
        ((Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose : ℤ) := by
    have hnat : TopologicalSpace.dim Y.over.left =
        (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose :=
      SmoothOfRelativeDimension.dim_eq Y.structureMap _
    rw [hnat]
  have hsub :
      (tangentFirstChernClass Y.over
        (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose).2.2 (β - β₁) =
      (tangentFirstChernClass Y.over
        (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose).2.2 β -
      (tangentFirstChernClass Y.over
        (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose).2.2 β₁ := by
    exact map_sub _ β β₁
  rw [hsum1, hsum2, hsum3, hsub, hdim, hsplit_sum]
  push_cast
  have hcard_int : (s : ℤ) = (I.card : ℤ) + (Iᶜ.card : ℤ) := by
    have h := congrArg (fun n : ℕ => (n : ℤ)) hcard.symm
    rw [Nat.cast_add] at h
    exact h
  rw [hcard_int]
  ring

end HodgeAtoms
