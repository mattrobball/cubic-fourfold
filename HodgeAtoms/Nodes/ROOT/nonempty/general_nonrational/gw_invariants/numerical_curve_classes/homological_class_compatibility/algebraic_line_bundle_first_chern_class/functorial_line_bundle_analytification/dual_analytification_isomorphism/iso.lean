module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.dual_analytification_isomorphism.pairing.nonvanishing

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open TauCeti.SheafOfModules TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- The fibrewise dual analytification isomorphism
`(L^∨)^an_z ≅ ((L^an)_z)^∨`: in the charts `indexAt z` of both analytic bundles it is
`c ↦ (w ↦ ⟨δ_i, e_j⟩(z) · c · w)`, where `⟨δ_i, e_j⟩` is the algebraic duality pairing of
the chosen generators, a unit at `z`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.dual_analytification_isomorphism.iso"]
noncomputable def dualAnalytificationIso (Y : Over (Spec ↧ℂ)) (L : InvertibleSheaf Y.left)
    (z : ComplexPoint Y) :
    (generalAnalyticLineBundle Y (InvertibleSheaf.dual L)).Fiber z ≃L[ℂ]
      ((generalAnalyticLineBundle Y L).Fiber z →L[ℂ] ℂ) :=
  (ContinuousLinearEquiv.unitsEquivAut ℂ
      (Units.mk0 (Point.evaluate _ (dualAnalytificationPairing Y L
        ((generalAnalyticLineBundle Y (InvertibleSheaf.dual L)).indexAt z)
        ((generalAnalyticLineBundle Y L).indexAt z)) z)
        (dualAnalytificationPairing_nonvanishing Y L _ _ z
          ⟨(generalAnalyticLineBundle Y (InvertibleSheaf.dual L)).mem_baseSet_at z,
            (generalAnalyticLineBundle Y L).mem_baseSet_at z⟩))).trans
    ({ toFun := fun c => c • ContinuousLinearMap.id ℂ ℂ
       invFun := fun f => f 1
       map_add' := fun a b => by ext; simp
       map_smul' := fun a b => by ext; simp
       left_inv := fun c => by simp
       right_inv := fun f => by ext; simp
       continuous_toFun := continuous_id.smul continuous_const
       continuous_invFun := (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).continuous } :
      ℂ ≃L[ℂ] (ℂ →L[ℂ] ℂ))

end HodgeAtoms
