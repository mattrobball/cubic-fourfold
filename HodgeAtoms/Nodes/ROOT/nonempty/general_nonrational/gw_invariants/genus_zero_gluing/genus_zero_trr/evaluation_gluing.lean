module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.support_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cut_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.formula.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.first_psi
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.boundary_image
public section

open CategoryTheory AlgebraicGeometry
open scoped DirectSum

namespace HodgeAtoms

open scoped Classical

open TauCeti.AlgebraicGeometry.Chow (ChowGroup)

set_option backward.isDefEq.respectTransparency false

/-- The labelled boundary formula for the psi-capped evaluation cycle
in the graded rational Chow group of the target power. -/
@[blueprint "HodgeAtoms.trrEvaluationClass_gluing"]
theorem trrEvaluationClass_gluing
    (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (s : ℕ) (k l m : ℕ) (p : Fin s → ℕ)
    (hβ : β ∈ projectiveEffectiveCurveHomology Y.over)
    (hn : 0 ≤ descendantCycleDim Y (s + 3) (Fin.cons (k + 1) (Fin.cons l (Fin.cons m p))) β)
    (D : Finset (AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)))
    (hD : ∀ δ, δ ∈ D ↔ δ ∈ projectiveEffectiveCurveHomology Y.over ∧
      β - δ ∈ projectiveEffectiveCurveHomology Y.over) :
    letI : IsLocallyNoetherian (schemePower Y.over (s + 3)).left :=
      (schemePower_projective_integral Y (s + 3)).2.1
    let A := fun d : ℤ => TensorProduct ℤ ℚ (ChowGroup (schemePower Y.over (s + 3)).left d)
    DirectSum.lof ℚ ℤ A _ (descendantEvaluationCycle Y (s + 3) β
      (Fin.cons (k + 1) (Fin.cons l (Fin.cons m p)))) =
      ∑ β₁ ∈ D,
        ∑ I ∈ (Finset.univ : Finset (Finset (Fin s))).filter (fun I => β₁ ≠ 0 ∨ 3 ≤ I.card + 2),
          let J := Iᶜ
          let eI := I.orderEmbOfFin rfl
          let eJ := J.orderEmbOfFin rfl
          DirectSum.lof ℚ ℤ A _ (trrCutProduct Y I _ _
            (descendantEvaluationCycle Y (I.card + 2) β₁
              (Fin.snoc (α := fun _ => ℕ) (Fin.cons k (fun t => p (eI t))) 0))
            (descendantEvaluationCycle Y (J.card + 3) (β - β₁)
              (Fin.cons 0 (Fin.cons l (Fin.cons m (fun t => p (eJ t))))))) := by
  intro A
  obtain ⟨Z, hZ, hpsi⟩ := trrFirstPsi_boundary Y β s hβ D hD
  have h := trrEvaluation_map_step Y (s + 2) β (Fin.cons l (Fin.cons m p)) k
  dsimp only at h
  refine h.trans ?_
  rw [hpsi, map_sum]
  refine Finset.sum_congr rfl fun δ hδ => ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun I hI =>
    trrBoundaryCycle_image Y β δ s I k l m p (Z δ I) (hZ δ hδ I hI)

end HodgeAtoms
