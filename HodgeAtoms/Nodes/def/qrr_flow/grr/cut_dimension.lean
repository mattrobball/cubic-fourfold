module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_cycle
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.marking_cycle
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.branch_sum
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.cut_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation.api.dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_class
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public noncomputable section
open AlgebraicTopology

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack

set_option backward.isDefEq.respectTransparency false

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)
open QRR
local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))


theorem qrrFlowGRRDimension (F : SmoothProjectiveComplexVariety)
    (n : ℕ) (k : Fin n → ℕ) (q l m c : ℕ) (S : Finset (Fin n)) (δ γ : H₂(F)) :
    let L := Fin.snoc (α := fun _ => ℕ) (fun i => k (S.orderEmbOfFin rfl i)) m
    let R := Fin.cons (α := fun _ => ℕ) c (Fin.snoc (α := fun _ => ℕ)
          (fun i => k (Sᶜ.orderEmbOfFin rfl i)) q)
    let dl := fun h : ℕ => gwVirtualDimension F (S.card+1) δ - (∑ t, L t : ℕ) - h
    let dr := fun v h : ℕ => gwVirtualDimension F (Sᶜ.card+2) γ - (∑ t, R t : ℕ) - h - l - v
    let b := Fin.snoc (α := fun _ => ℕ) k q
    ∀ s v h : ℕ, v+h ≤ s →
      gwVirtualDimension F (n+1) (δ+γ) - ∑ i, (b i : ℤ) - ((s+(l+m+c+1) : ℕ) : ℤ) =
        dl h + dr v (s-v-h) - (TopologicalSpace.dim F.over.left : ℤ) := by
  dsimp only
  intro s v h hvh
  haveI : SmoothOfRelativeDimension
      (Smooth.exists_smoothOfRelativeDimension F.structureMap).choose F.structureMap :=
    (Smooth.exists_smoothOfRelativeDimension F.structureMap).choose_spec
  have hsumI :
      (∑ i ∈ S, (k i : ℤ)) =
        ∑ t : Fin S.card, (k (S.orderEmbOfFin rfl t) : ℤ) := by
    have h := Finset.sum_map (Finset.univ : Finset (Fin S.card))
      (S.orderEmbOfFin rfl).toEmbedding (fun i : Fin n => (k i : ℤ))
    rw [Finset.map_orderEmbOfFin_univ S rfl] at h
    exact h
  have hsumJ :
      (∑ i ∈ Sᶜ, (k i : ℤ)) =
        ∑ t : Fin Sᶜ.card, (k (Sᶜ.orderEmbOfFin rfl t) : ℤ) := by
    have h := Finset.sum_map (Finset.univ : Finset (Fin Sᶜ.card))
      (Sᶜ.orderEmbOfFin rfl).toEmbedding (fun i : Fin n => (k i : ℤ))
    rw [Finset.map_orderEmbOfFin_univ Sᶜ rfl] at h
    exact h
  have hsplit_sum :
      (∑ i : Fin n, (k i : ℤ)) =
        (∑ t : Fin S.card, (k (S.orderEmbOfFin rfl t) : ℤ)) +
        (∑ t : Fin Sᶜ.card, (k (Sᶜ.orderEmbOfFin rfl t) : ℤ)) := by
    have h := Finset.sum_add_sum_compl S (fun i : Fin n => (k i : ℤ))
    rw [hsumI, hsumJ] at h
    exact h.symm
  have hcard : S.card + Sᶜ.card = n := by
    simp
  have hdim :
      (TopologicalSpace.dim F.over.left : ℤ) =
        ((Smooth.exists_smoothOfRelativeDimension F.structureMap).choose : ℤ) := by
    have hnat : TopologicalSpace.dim F.over.left =
        (Smooth.exists_smoothOfRelativeDimension F.structureMap).choose :=
      SmoothOfRelativeDimension.dim_eq F.structureMap _
    rw [hnat]
  have hsumL : ((∑ t : Fin (S.card + 1),
        Fin.snoc (α := fun _ => ℕ) (fun i => k (S.orderEmbOfFin rfl i)) m t : ℕ) : ℤ)
      = (∑ t : Fin S.card, (k (S.orderEmbOfFin rfl t) : ℤ)) + (m : ℤ) := by
    rw [Nat.cast_sum, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have hsumR : ((∑ t : Fin (Sᶜ.card + 2),
        Fin.cons (α := fun _ => ℕ) c
          (Fin.snoc (α := fun _ => ℕ) (fun i => k (Sᶜ.orderEmbOfFin rfl i)) q) t : ℕ) : ℤ)
      = (c : ℤ) + ((∑ t : Fin Sᶜ.card, (k (Sᶜ.orderEmbOfFin rfl t) : ℤ)) + (q : ℤ)) := by
    rw [Nat.cast_sum, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have hsumB :
      (∑ i : Fin (n + 1), ((Fin.snoc (α := fun _ => ℕ) k q i : ℕ) : ℤ))
        = (∑ i : Fin n, (k i : ℤ)) + (q : ℤ) := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have e1 := Stack.gwVirtualDimension_eq F
    (Smooth.exists_smoothOfRelativeDimension F.structureMap).choose (n + 1) (δ + γ)
  have e2 := Stack.gwVirtualDimension_eq F
    (Smooth.exists_smoothOfRelativeDimension F.structureMap).choose (S.card + 1) δ
  have e3 := Stack.gwVirtualDimension_eq F
    (Smooth.exists_smoothOfRelativeDimension F.structureMap).choose (Sᶜ.card + 2) γ
  have hadd : (tangentFirstChernClass F.over
        (Smooth.exists_smoothOfRelativeDimension F.structureMap).choose).2.2 (δ + γ) =
      (tangentFirstChernClass F.over
        (Smooth.exists_smoothOfRelativeDimension F.structureMap).choose).2.2 δ +
      (tangentFirstChernClass F.over
        (Smooth.exists_smoothOfRelativeDimension F.structureMap).choose).2.2 γ :=
    map_add _ _ _
  have hcast : ((s - v - h : ℕ) : ℤ) = (s : ℤ) - (v : ℤ) - (h : ℤ) := by
    rw [Nat.cast_sub (by omega : h ≤ s - v), Nat.cast_sub (by omega : v ≤ s)]
  rw [e1, e2, e3, hadd, hsumB, hsumL, hsumR, hsplit_sum, hdim, hcast]
  push_cast
  have hcard_int : (n : ℤ) = (S.card : ℤ) + (Sᶜ.card : ℤ) := by
    have h := congrArg (fun n : ℕ => (n : ℤ)) hcard.symm
    rw [Nat.cast_add] at h
    exact h
  rw [hcard_int]
  ring

end HodgeAtoms
