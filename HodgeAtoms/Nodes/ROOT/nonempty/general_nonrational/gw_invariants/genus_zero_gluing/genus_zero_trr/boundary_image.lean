module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.support_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cut_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.formula.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.boundary_cycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.boundary_cycle.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.dimension_add
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.unfold.api
public section

open CategoryTheory AlgebraicGeometry
open scoped DirectSum

namespace HodgeAtoms

open Stack

open scoped Classical

open TauCeti.AlgebraicGeometry.Chow (ChowGroup)

set_option backward.isDefEq.respectTransparency false

/-- The image of one matched class with arbitrary remaining cotangent powers. -/
@[blueprint "HodgeAtoms.trrBoundaryCycle_image"]
theorem trrBoundaryCycle_image
    (Y : SmoothProjectiveComplexVariety)
    (β δ : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (s : ℕ) (I : Finset (Fin s)) (k l m : ℕ) (p : Fin s → ℕ)
    (z : ∀ m : ℤ, rationalChowGroup (stableMapDMRealization Y (s + 3) β).X m)
    (hz : trrBoundaryCycle Y β δ I z) :
    letI : IsLocallyNoetherian (schemePower Y.over (s + 3)).left :=
      (schemePower_projective_integral Y (s + 3)).2.1
    let A := fun d : ℤ => TensorProduct ℤ ℚ (ChowGroup (schemePower Y.over (s + 3)).left d)
    trrEvaluation_map Y (s + 3) β (Fin.cons k (Fin.cons l (Fin.cons m p)))
      (descendantCycleDim Y (s + 3) (Fin.cons (k + 1) (Fin.cons l (Fin.cons m p))) β) z =
          let J := Iᶜ
          let eI := I.orderEmbOfFin rfl
          let eJ := J.orderEmbOfFin rfl
          DirectSum.lof ℚ ℤ A _ (trrCutProduct Y I _ _
            (descendantEvaluationCycle Y (I.card + 2) δ
              (Fin.snoc (α := fun _ => ℕ) (Fin.cons k (fun t => p (eI t))) 0))
            (descendantEvaluationCycle Y (J.card + 3) (β - δ)
              (Fin.cons 0 (Fin.cons l (Fin.cons m (fun t => p (eJ t))))))) := by
  intro A
  obtain ⟨C, hf, he⟩ := trrBoundaryCycle_capped Y β δ s I k l m p z hz
  have hd := trr_descendantCycleDim_add Y β δ s k l m p I
  have hdeg : descendantCycleDim Y (s+3) (Fin.cons (k+1) (Fin.cons l (Fin.cons m p))) β =
      descendantCycleDim Y (I.card + 2)
        (Fin.snoc (α := fun _ => ℕ) (Fin.cons k (fun t => p (I.orderEmbOfFin rfl t))) 0) δ +
      descendantCycleDim Y (Iᶜ.card + 3)
        (Fin.cons 0 (Fin.cons l (Fin.cons m (fun t => p (Iᶜ.orderEmbOfFin rfl t))))) (β-δ) -
      (TopologicalSpace.dim Y.over.left : ℤ) := by omega
  rw [hdeg, trrEvaluation_map_eq, hf, Pi.single_eq_same, he]
  simp only [trrEvaluation_push_descendant]
  let v := Fin.snoc (α := fun _ => ℕ) (Fin.cons k (fun t => p (I.orderEmbOfFin rfl t))) 0
  let w : Fin (Iᶜ.card+3) → ℕ :=
    Fin.cons 0 (Fin.cons l (Fin.cons m (fun t => p (Iᶜ.orderEmbOfFin rfl t))))
  exact congrArg₂ (fun a b : ℤ => DirectSum.lof ℚ ℤ A _ (trrCutProduct Y I a b
    (trrEvaluation_push Y (I.card+2) δ a (descendantPsiCapClass Y (I.card+2) δ v a))
    (trrEvaluation_push Y (Iᶜ.card+3) (β-δ) b (descendantPsiCapClass Y (Iᶜ.card+3) (β-δ) w b))))
    (descendantCycleDim_eq Y _ v δ) (descendantCycleDim_eq Y _ w (β-δ))

end HodgeAtoms
