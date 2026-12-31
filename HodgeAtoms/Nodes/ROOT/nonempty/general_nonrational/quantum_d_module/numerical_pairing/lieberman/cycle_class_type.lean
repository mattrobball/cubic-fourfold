module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.degree_rational_curve_step.resolution_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.cycle_class_hodge.component_class_hodge.holomorphic_pullback_type_vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.api.cycles_of_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group_public.curveEquivalence
import TauCeti.AlgebraicGeometry.Chow.Basic

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace HodgeAtoms



open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
  (oneCycleGroup curveEquivalence)

/-- The complex Kronecker pairing of a rational Chow one-cycle class with any class in
`H^{2,0} + H^{0,2}` vanishes. For a curve, this is the vanishing in the proof of
Voisin's Proposition 11.20 (Hodge Theory and Complex Algebraic Geometry I, §11.1.3). -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.cycle_class_type"]
theorem liebermanCycleClassType
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
    [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))]
    (N : ℕ) [SmoothOfRelativeDimension N X.hom]
    [T2Space (ComplexPoint X)] [SecondCountableTopology (ComplexPoint X)] :
    let T := TopCat.of (ComplexPoint X)
    let C := T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2
    let P : Submodule ℂ C := (deRhamClass (E := Fin N → ℂ) (ComplexPoint X)).2 2 0 ⊔
      (deRhamClass (E := Fin N → ℂ) (ComplexPoint X)).2 0 2
    ∀ ξ ∈ P, ∀ a : TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup X.left 1),
      mixedKroneckerPairing ℂ T 2 ξ (projectiveCycleClass X 1 a) = 0 := by
  intro T C P ξ hξ a
  haveI : AlgebraicGeometry.IsNoetherian X.left :=
    AlgebraicGeometry.isNoetherian_of_isProjective X
  haveI : CompactSpace X.left := inferInstance
  have key : ∀ w : oneCycleGroup X.left,
      mixedKroneckerPairing ℂ T 2 ξ (projectiveCycleClass X 1
        ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
          (AddSubgroup.inclusion (show oneCycleGroup X.left ≤
            TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension X.left 1 from
            fun _ hZ => (HodgeAtoms.oneCycleGroup_eq_cyclesOfDimension X.left) ▸ hZ) w))) = 0 := by
    have hsingle : ∀ x : {y : X.left // Order.height y = 1},
        mixedKroneckerPairing ℂ T 2 ξ (projectiveCycleClass X 1
          ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
            (AddSubgroup.inclusion (show oneCycleGroup X.left ≤
              TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension X.left 1 from
              fun _ hZ => (HodgeAtoms.oneCycleGroup_eq_cyclesOfDimension X.left) ▸ hZ)
              ((curveEquivalence X.left).symm (Finsupp.single x 1))))) = 0 := by
      intro x
      obtain ⟨C, hCCurve, hCInt, hCLoc, hCProjective, hCNoetherian, hCDim,
        i, hClosed, hGeneric, Y, hYInt, hYLoc, hYSmooth, hYProjective,
        hYConnected, hYT2, hYSecondCountable, r, hRProjective, hBir,
        hClass, -⟩ :=
        HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.degreeRationalCurveStepResolutionData
          X x (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial X.left)
      letI : AlgebraicGeometry.IsIntegral Y.left := hYInt
      letI : IsLocallyNoetherian Y.left := hYLoc
      letI : SmoothOfRelativeDimension 1 Y.hom := hYSmooth
      letI : IsProjective Y.hom := hYProjective
      letI : ConnectedSpace Y.left := hYConnected
      letI : T2Space (ComplexPoint Y) := hYT2
      letI : SecondCountableTopology (ComplexPoint Y) := hYSecondCountable
      have hClass' : projectiveCycleClass X 1
          ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
            (AddSubgroup.inclusion (show oneCycleGroup X.left ≤
              TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension X.left 1 from
              fun _ hZ => (HodgeAtoms.oneCycleGroup_eq_cyclesOfDimension X.left) ▸ hZ)
              ((curveEquivalence X.left).symm (Finsupp.single x 1)))) =
          Singular.homologyMap ℚ 2 (TopCat.ofHom (Point.continuousMap (r ≫ i)))
            (HodgeAtoms.rationalFundamentalClass 1 Y) := hClass
      rw [hClass']
      obtain ⟨u, hu, v, hv, huv⟩ := (@Submodule.mem_sup ℂ
        ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2).obj
          (Opposite.op (TopCat.of (ComplexPoint X)))) _ _
        (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2).obj
          (Opposite.op (TopCat.of (ComplexPoint X)))).isModule) ξ
        ((deRhamClass (E := Fin N → ℂ) (ComplexPoint X)).2 2 0)
        ((deRhamClass (E := Fin N → ℂ) (ComplexPoint X)).2 0 2)).mp hξ
      have hu0 : TopCat.singularCohomologyMap
          (TopCat.ofHom (Point.continuousMap (r ≫ i))) 2 u = 0 := by
        have h := HodgeAtoms.holomorphic_pullback_type_vanishing Y X 1 N (r ≫ i) 2 0
          (Or.inl (by norm_num)) u hu
        rw [TauCeti.singularCohomologyFunctor_map] at h
        exact h
      have hv0 : TopCat.singularCohomologyMap
          (TopCat.ofHom (Point.continuousMap (r ≫ i))) 2 v = 0 := by
        have h := HodgeAtoms.holomorphic_pullback_type_vanishing Y X 1 N (r ≫ i) 0 2
          (Or.inr (by norm_num)) v hv
        rw [TauCeti.singularCohomologyFunctor_map] at h
        exact h
      have hnat := HodgeAtoms.mixedKroneckerPairing_naturality ℂ
        (TopCat.ofHom (Point.continuousMap (r ≫ i))) 2 ξ
        (HodgeAtoms.rationalFundamentalClass 1 Y)
      rw [← hnat, ← huv]
      have hu0' : (TopCat.singularCohomologyMap
          (TopCat.ofHom (Point.continuousMap (r ≫ i))) 2).hom u = 0 := hu0
      have hv0' : (TopCat.singularCohomologyMap
          (TopCat.ofHom (Point.continuousMap (r ≫ i))) 2).hom v = 0 := hv0
      have hxy : (TopCat.singularCohomologyMap
          (TopCat.ofHom (Point.continuousMap (r ≫ i))) 2).hom (u + v) = 0 := by
        have h := map_add (TopCat.singularCohomologyMap
          (TopCat.ofHom (Point.continuousMap (r ≫ i))) 2).hom u v
        exact h.trans ((congrArg₂ (· + ·) hu0' hv0').trans (add_zero (0 :
          ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2).obj
            (Opposite.op (TopCat.of (ComplexPoint Y)))))))
      have hgoal : ((mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint Y)) 2)
          ((TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap (r ≫ i))) 2) (u + v)))
          (HodgeAtoms.rationalFundamentalClass 1 Y) = 0 := by
        rw [show (TopCat.singularCohomologyMap
            (TopCat.ofHom (Point.continuousMap (r ≫ i))) 2) (u + v) = 0 from hxy]
        simp
      exact hgoal
    intro w
    have hfin : ∀ u : {y : X.left // Order.height y = 1} →₀ ℤ,
        mixedKroneckerPairing ℂ T 2 ξ (projectiveCycleClass X 1
          ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
            (AddSubgroup.inclusion (show oneCycleGroup X.left ≤
              TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension X.left 1 from
              fun _ hZ => (HodgeAtoms.oneCycleGroup_eq_cyclesOfDimension X.left) ▸ hZ)
              ((curveEquivalence X.left).symm u)))) = 0 := by
      intro u
      refine Finsupp.induction_linear u ?_ ?_ ?_
      · simp
      · intro f g hf hg
        simp [map_add, TensorProduct.tmul_add, hf, hg]
      · intro x n
        have hnx : Finsupp.single x n = n • Finsupp.single x (1 : ℤ) := by
          rw [Finsupp.smul_single]; simp [smul_eq_mul]
        rw [hnx, map_smul]
        simp [map_zsmul, TensorProduct.tmul_smul, hsingle x]
    have hw := hfin ((curveEquivalence X.left) w)
    rwa [LinearEquiv.symm_apply_apply] at hw
  refine TensorProduct.inductionOn a ?_ ?_
  · intro q z
    obtain ⟨c, hc⟩ := TauCeti.AlgebraicGeometry.Chow.cycleClass_surjective z
    have hq : q ⊗ₜ[ℤ] z = q • ((1 : ℚ) ⊗ₜ[ℤ] z) := by
      rw [TensorProduct.smul_tmul']; simp [smul_eq_mul]
    have hw : TauCeti.AlgebraicGeometry.Chow.cycleClass
          (AddSubgroup.inclusion (show oneCycleGroup X.left ≤
            TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension X.left 1 from
            fun _ hZ => (HodgeAtoms.oneCycleGroup_eq_cyclesOfDimension X.left) ▸ hZ)
            ⟨c.1, (HodgeAtoms.oneCycleGroup_eq_cyclesOfDimension X.left).symm ▸ c.2⟩) = z := by
      have hcc : (AddSubgroup.inclusion (show oneCycleGroup X.left ≤
            TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension X.left 1 from
            fun _ hZ => (HodgeAtoms.oneCycleGroup_eq_cyclesOfDimension X.left) ▸ hZ)
            ⟨c.1, (HodgeAtoms.oneCycleGroup_eq_cyclesOfDimension X.left).symm ▸ c.2⟩) = c :=
        Subtype.ext rfl
      rw [hcc]; exact hc
    rw [hq, map_smul, map_smul, ← hw]
    simp [key]
  · intro a b ha hb
    simp [map_add, ha, hb]

end HodgeAtoms
