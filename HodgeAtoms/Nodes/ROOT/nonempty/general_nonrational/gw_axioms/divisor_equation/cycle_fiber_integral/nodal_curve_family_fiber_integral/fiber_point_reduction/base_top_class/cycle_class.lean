module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolved_cycle_candidate.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.restrict_alpha_caps.dehomog
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.child1.projective_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.point_normalization.analytic_fundamental_class_public.complexSpecIdentity_isProjective
import TauCeti.AlgebraicGeometry.Chow.DivisorClass

public section

open AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms.Stack

/-- The projective cycle class of the whole base is its complex-oriented fundamental class. -/
@[blueprint "nodal_curve_base_top_class_cycle_class"]
theorem nodalCurve_baseTopClass_cycleClass
    (d : ℕ)
    (T : Over (Spec (.of ℂ)))
    [AlgebraicGeometry.IsIntegral T.left] [IsLocallyNoetherian T.left] [IsProjective T.hom]
    [SmoothOfRelativeDimension d T.hom]
    [LocallyOfFiniteType (T.left ↘ Spec (.of ℂ))] :
    let cZ : Homology ℤ (TopCat.of (ComplexPoint T)) (2 * d) :=
      Classical.choose (ExistsUnique.exists (integral_complex_fundamental_class d T))
    let cQ : Homology ℚ (TopCat.of (ComplexPoint T)) (2 * d) :=
      (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1
        (TopCat.of (ComplexPoint T)) (2 * d) cZ
    projectiveCycleClass T (d : ℤ)
      ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
        (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 T.left) (d : ℤ))) = cQ := by
  classical
  intro cZ cQ
  have hOrder : Order.krullDim T.left = (d : WithBot ℕ∞) :=
    SmoothOfRelativeDimension.orderKrullDim_eq_complex (f := T.hom) (d := d)
  have hDimTop : topologicalKrullDim T.left = (d : WithBot ℕ∞) := by
    rw [Scheme.topologicalKrullDim_eq_orderKrullDim]
    exact hOrder
  have hα : ((HodgeAtoms.Chow.closedSubschemeCycle (𝟙 T.left) (d : ℤ)) :
        AlgebraicCycle T.left ℤ) =
      Function.locallyFinsuppWithin.single (genericPoint T.left) 1 := by
    ext z
    have hz := (HodgeAtoms.IncidenceChowClass.reduced_closedSubschemeCycle_apply
      (𝟙 T.left) d hOrder.le).1 z
    have hiff : z ∈ TauCeti.AlgebraicGeometry.Chow.pointsOfDimension T.left (d : ℤ) ↔
        z = genericPoint T.left :=
      TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension_iff_eq_genericPoint ℂ hDimTop
    simp only [Function.locallyFinsuppWithin.single_apply]
    have hz' : (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 T.left) (d : ℤ) :
          AlgebraicCycle T.left ℤ) z =
        if z ∈ TauCeti.AlgebraicGeometry.Chow.pointsOfDimension T.left (d : ℤ) then 1 else 0 :=
      hz
    rw [hz']
    by_cases h : z ∈ TauCeti.AlgebraicGeometry.Chow.pointsOfDimension T.left (d : ℤ)
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun hg => h (hiff.mpr hg))]
  have hpushid : TauCeti.AlgebraicGeometry.Chow.cyclesPushforward
        (𝟙 T.left) (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 T.left) (d : ℤ)) =
      HodgeAtoms.Chow.closedSubschemeCycle (𝟙 T.left) (d : ℤ) := by
    apply Subtype.ext
    rw [TauCeti.AlgebraicGeometry.Chow.coe_cyclesPushforward, AlgebraicCycle.map_id]
  have hf : IsProjective
      (Limits.pullback.fst T.hom (𝟙 (Spec (.of ℂ)))) :=
    (HodgeAtoms.isProjective_pullback_fst T.hom (𝟙 (Spec (.of ℂ)))).2
      HodgeAtoms.complexSpecIdentity_isProjective
  have hProjId : IsProjective (𝟙 T.left) := by
    have h := HodgeAtoms.isProjective_comp_iso
      (asIso (Limits.pullback.fst T.hom (𝟙 (Spec (.of ℂ))))).symm hf
    simpa using h
  haveI : IsProjective ((𝟙 T : T ⟶ T).left) := hProjId
  have hBir : Scheme.BirationalOver ((𝟙 T : T ⟶ T).left) (𝟙 T.left) :=
    Scheme.BirationalOver.refl _
  have hformula := (Classical.choose_spec
    HodgeAtoms.rationalEquivalenceAndProperPushforward T T d (𝟙 T) 1
    (TauCeti.AlgebraicGeometry.Chow.cycleClass
      (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 T.left) (d : ℤ)))).2
    T T d (𝟙 T) hDimTop
    (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 T.left) (d : ℤ)) hα T (𝟙 T) hBir
  have hpushid' : TauCeti.AlgebraicGeometry.Chow.cyclesPushforward
        ((𝟙 T : T ⟶ T).left) (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 T.left) (d : ℤ)) =
      HodgeAtoms.Chow.closedSubschemeCycle (𝟙 T.left) (d : ℤ) := hpushid
  rw [HodgeAtoms.projectiveCycleClass_ofNat, ← hpushid']
  rw [hformula, HodgeAtoms.resolvedCycleCandidate_single T d T (𝟙 T) inferInstance
    inferInstance hDimTop T (𝟙 T) hProjId hBir]
  have hid : (𝟙 T) ≫ (𝟙 T) = 𝟙 T := Category.id_comp _
  rw [hid]
  have hmap : TopCat.ofHom (Point.continuousMap (𝟙 T)) =
      𝟙 (TopCat.of (ComplexPoint T)) :=
    complexAnalytification.map_id T
  rw [hmap, homologyMap_id ℚ (TopCat.of (ComplexPoint T)) (2 * d), LinearMap.id_apply]
  rw [HodgeAtoms.rationalFundamentalClass_eq_analytic_orientation]

end HodgeAtoms.Stack
