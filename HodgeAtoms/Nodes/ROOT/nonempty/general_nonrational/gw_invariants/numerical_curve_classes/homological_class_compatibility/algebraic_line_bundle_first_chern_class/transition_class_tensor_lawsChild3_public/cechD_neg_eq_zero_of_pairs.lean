module

public meta import HodgeAtoms.Blueprint.Attr
public import Oka.Topology.Sheaves.Cohomology.CechDegreeOne
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_lawsChild1

@[expose] public section

open CategoryTheory TopologicalSpace Opposite

namespace HodgeAtoms


/-- For a presheaf of abelian groups, if the pair components of a degree-one Čech cochain
satisfy the cocycle equation on every triple overlap, its negative lies in the kernel of
Oka's Čech differential. -/
theorem cechD_neg_eq_zero_of_pairs {Y : TopCat.{u}} {ι : Type v}
    (U : ι → Opens Y) (P : TopCat.Presheaf AddCommGrpCat.{u} Y)
    (g : TopCat.Presheaf.CechCochain U P 1)
    (hg : ∀ i j k,
      P.map (homOfLE (show U i ⊓ U j ⊓ U k ≤ U i ⊓ U j from inf_le_left)).op (cechPair g i j) +
        P.map (homOfLE (show U i ⊓ U j ⊓ U k ≤ U j ⊓ U k from
          le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op (cechPair g j k) =
      P.map (homOfLE (show U i ⊓ U j ⊓ U k ≤ U i ⊓ U k from
          le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op (cechPair g i k)) :
    TopCat.Presheaf.cechD U P 1 (-g) = 0 := by
  open TopCat.Presheaf in
  rw [map_neg, neg_eq_zero]
  funext σ
  have hW : cechOpen U σ ≤ U (σ 0) ⊓ U (σ 1) ⊓ U (σ 2) :=
    le_inf (le_inf (iInf_le _ 0) (iInf_le _ 1)) (iInf_le _ 2)
  have face (j : Fin 3) (a b : ι) (h : cechOpen U σ ≤ U a ⊓ U b)
      (hface : σ ∘ j.succAbove = ![a, b]) :
      P.map (homOfLE (cechOpen_le_comp U σ j.succAbove)).op (g (σ ∘ j.succAbove)) =
        P.map (homOfLE h).op (cechPair g a b) := by
    have transport (ρ : Fin 2 → ι) (hρ : ρ = ![a, b]) (hρ' : cechOpen U σ ≤ cechOpen U ρ) :
        P.map (homOfLE hρ').op (g ρ) = P.map (homOfLE h).op (cechPair g a b) := by
      subst ρ
      rw [cechPair, map_homOfLE_map_homOfLE]
    exact transport _ hface _
  have h₀ := face 0 (σ 1) (σ 2)
    (hW.trans (le_inf (inf_le_left.trans inf_le_right) inf_le_right))
    (by funext a; fin_cases a <;> rfl)
  have h₁ := face 1 (σ 0) (σ 2)
    (hW.trans (le_inf (inf_le_left.trans inf_le_left) inf_le_right))
    (by funext a; fin_cases a <;> rfl)
  have h₂ := face 2 (σ 0) (σ 1) (hW.trans inf_le_left)
    (by funext a; fin_cases a <;> rfl)
  have h := congrArg (P.map (homOfLE hW).op).hom (hg (σ 0) (σ 1) (σ 2))
  simp only [map_add, map_homOfLE_map_homOfLE] at h
  rw [cechD_apply, Fin.sum_univ_three, h₀, h₁, h₂]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
    show (-1 : ℤ) ^ (2 : ℕ) = 1 by decide, neg_one_zsmul, one_zsmul, Pi.zero_apply]
  unfold cechPair
  simp only [map_homOfLE_map_homOfLE]
  rw [← h]
  abel

end HodgeAtoms
