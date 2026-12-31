module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.child1
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward.dual_cap
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api

public section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory MonoidalCategory

attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

/-- In cycle degree zero the cohomological cycle class is the Poincaré dual of the
homological cycle class. -/
theorem projectiveCohomologicalClass_ofNat_zero
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
    [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))]
    (m : ℕ) [SmoothOfRelativeDimension m X.hom]
    (a : TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup X.left 0)) :
    projectiveCohomologicalClass X m 0 a =
      (smoothProjectivePoincareDuality X m 0 (Nat.zero_le m)).toLinearMap
        (projectiveCycleClass X 0 a) := by
  rfl

namespace Nodes

/-- The rational cap product with the orientation fundamental class is the standard cap
product of the canonical comparison of the class. -/
theorem rationalCapWithFundamentalClass_eq_capFundamentalClass
    (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Fin n → ℝ) M] [CompactSpace M]
    (o : TauCeti.HomologicalOrientation M (Fin n → ℝ) n)
    (p q : ℕ) (hpq : p + q = n)
    (α : (TopCat.of M).singularCohomology (𝟙_ (ModuleCat ℚ)) ℚ
      (𝟙_ (ModuleCat ℚ)) p) :
    rationalCapWithFundamentalClass n M o p q hpq α =
      HodgeAtoms.capFundamentalClass ℚ n M o p q hpq
        (HodgeAtoms.cohomologyModelFun ℚ (TopCat.of M) p α) := by
  have hunfold :
      rationalCapWithFundamentalClass n M o p q hpq α =
        HodgeAtoms.capFundamentalClass ℚ n M o p q hpq
          ((HodgeAtoms.cochainModelComparison ℚ (TopCat.of M) p).symm.toLinearEquiv.toLinearMap α) := by
    rfl
  rw [hunfold]
  have ha : ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) p).mapIso
      (bettiHcCochainIso ℚ (TopCat.of M))).hom.hom α =
        (HodgeAtoms.cochainModelComparison ℚ (TopCat.of M) p).symm.toLinearEquiv.toLinearMap α := by
    rw [HodgeAtoms.cochainModelComparison_eq_homologyMapIso ℚ (TopCat.of M) p]
    rfl
  change HodgeAtoms.capFundamentalClass ℚ n M o p q hpq
      ((HodgeAtoms.cochainModelComparison ℚ (TopCat.of M) p).symm.toLinearEquiv.toLinearMap α) =
    HodgeAtoms.capFundamentalClass ℚ n M o p q hpq
      (HodgeAtoms.cohomologyModelFun ℚ (TopCat.of M) p α)
  rw [← ha]

/-- The rational cap product with the orientation fundamental class is the Tau Ceti
singular cap product against the rational coefficient fundamental class. -/
theorem rationalCapWithFundamentalClass_eq_singularCapLinearMap
    (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Fin n → ℝ) M] [CompactSpace M]
    (o : TauCeti.HomologicalOrientation M (Fin n → ℝ) n)
    (p q : ℕ) (hpq : p + q = n)
    (α : (TopCat.of M).singularCohomology (𝟙_ (ModuleCat ℚ)) ℚ
      (𝟙_ (ModuleCat ℚ)) p) :
    rationalCapWithFundamentalClass n M o p q hpq α =
      (TopCat.of M).singularCapLinearMap ℚ hpq
        (HodgeAtoms.coefficientFundamentalClass ℚ n M o) α := by
  rw [rationalCapWithFundamentalClass_eq_capFundamentalClass n M o p q hpq α]
  rw [← HodgeAtoms.tauCap_capFundamentalClass_modelFun ℚ (M := M) p q hpq o α]
  rw [TopCat.singularCapLinearMap_apply]

end Nodes

end HodgeAtoms
