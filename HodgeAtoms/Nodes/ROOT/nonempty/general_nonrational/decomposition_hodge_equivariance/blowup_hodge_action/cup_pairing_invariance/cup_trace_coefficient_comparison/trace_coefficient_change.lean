module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.general_chain_coefficient_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance.real_form_invariance.rational_complex_comparison.integral_homology_cycle_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance.real_form_invariance.rational_complex_comparison.betti_hc_ulift_evaluation_on_cycle

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Algebra
open AlgebraicTopology.Singular
open scoped BigOperators CategoryTheory MonObj TensorProduct

namespace HodgeAtoms

/-- The Kronecker evaluation commutes with the coefficient change, read through the Betti
cochain comparisons: the complex evaluation of the coefficient-changed class against the complex
image of an integral cycle is the base change of the rational evaluation. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.cup_pairing_invariance.cup_trace_coefficient_comparison.trace_coefficient_change"]
theorem trace_coefficient_change
    (n : ℕ) (Y : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral Y.left]
    [SmoothOfRelativeDimension n Y.hom] [IsProjective Y.hom] [ConnectedSpace Y.left] :
    letI : AlgebraicGeometry.Smooth Y.hom := SmoothOfRelativeDimension.smooth n Y.hom
    let X := TopCat.of (ComplexPoint Y)
    letI : ∀ m : ℕ, Module ℚ
        (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
          (ModuleCat.of ℂ (ULift.{0} ℂ)) m).obj (Opposite.op X) : Type)) :=
      fun m ↦ Module.compHom _ (algebraMap ℚ ℂ)
    let j : ∀ m : ℕ,
        ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
          (ModuleCat.of ℚ (ULift.{0} ℚ)) m).obj (Opposite.op X) : Type)
        →ₗ[ℚ]
        ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
          (ModuleCat.of ℂ (ULift.{0} ℂ)) m).obj (Opposite.op X) : Type) :=
      fun m ↦ (@complexCoefficients.{0} (ComplexPoint Y) inferInstance m).1.1
    let eHC : ∀ m : ℕ,
        (X.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) m : Type)
        ≃ₗ[ℚ] Cohomology ℚ X m := fun m =>
      ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) m).mapIso
        (Classical.choose (betti_hc_cochain_comparison ℚ) X)).toLinearEquiv
    let hcC : ∀ m : ℕ,
        (X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) m : Type)
        ≃ₗ[ℂ] Cohomology ℂ X m := fun m =>
      ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) m).mapIso
        (Classical.choose (betti_hc_cochain_comparison ℂ) X)).toLinearEquiv
    ∀ (m : ℕ)
        (w : ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
          (ModuleCat.of ℚ (ULift.{0} ℚ)) m).obj (Opposite.op X) : Type))
        (z : Homology ℤ X m),
      cohomologyEquivDualHomology ℂ X m
          (hcC m ((actualComplexPointSingularCohomologyULiftIso Y ℂ m).toLinearEquiv
            (j m w)))
          ((generalChainCoefficientChange.1 (Int.castRingHom ℂ)).2.2.2.1 X m z)
        = algebraMap ℚ ℂ
          (cohomologyEquivDualHomology ℚ X m
            (eHC m ((actualComplexPointSingularCohomologyULiftIso Y ℚ m).toLinearEquiv w))
            ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 X m z)) := by
  intro X j eHC hcC m w z
  have : AlgebraicGeometry.Smooth Y.hom := SmoothOfRelativeDimension.smooth n Y.hom
  obtain ⟨z₀, hz₀, hzCoeff⟩ := integral_homology_cycle_coordinates X m z
  obtain ⟨zQ, hzQ, hzQChain⟩ := hzCoeff ℚ
  obtain ⟨zC, hzC, hzCChain⟩ := hzCoeff ℂ
  let LQ := X.singularCochainComplex (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ (ModuleCat.of ℚ (ULift.{0} ℚ))
  let LC := X.singularCochainComplex (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ (ModuleCat.of ℂ (ULift.{0} ℂ))
  let wC : LC.homology m := j m w
  obtain ⟨x, hx⟩ := LQ.moduleCat_homologyπ_surjective m w
  obtain ⟨y, hy⟩ := LC.moduleCat_homologyπ_surjective m wC
  have hQ := betti_hc_ulift_evaluation_on_cycle Y ℚ m x zQ z₀ hzQChain
  have hC := betti_hc_ulift_evaluation_on_cycle Y ℂ m y zC z₀ hzCChain
  rw [hx] at hQ
  rw [hy] at hC
  change cohomologyEquivDualHomology ℚ X m
      (eHC m ((actualComplexPointSingularCohomologyULiftIso Y ℚ m).toLinearEquiv w))
      ((SingularChainComplex ℚ X).homologyπ m zQ) = _ at hQ
  change cohomologyEquivDualHomology ℂ X m
      (hcC m ((actualComplexPointSingularCohomologyULiftIso Y ℂ m).toLinearEquiv (j m w)))
      ((SingularChainComplex ℂ X).homologyπ m zC) = _ at hC
  rw [← hzQ, ← hzC, hQ, hC]
  rw [eq_ratCast (algebraMap ℚ ℂ)]
  have hj : ((rationalToComplexBettiCoefficients X).1.2.1 m).hom w = wC := by
    have hp := (@complexCoefficients.{0} (ComplexPoint Y) inferInstance m).2.1
    exact (congrArg (fun p => p.1 w) hp).symm
  let R := ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)
  have hgen : ∀ (S : ShortComplex (ModuleCat.{0} ℂ)),
      (S.map R).homologyπ ≫ (S.mapHomologyIso R).hom = (S.mapCyclesIso R).hom ≫ R.map S.homologyπ := by
    intro S
    have h1 : (S.mapHomologyIso R).hom = (S.homologyData.left.map R).homologyIso.hom ≫
        R.map S.homologyData.left.homologyIso.inv := by
      rw [ShortComplex.LeftHomologyData.mapHomologyIso_eq S.homologyData.left]; rfl
    have h2 : (S.mapCyclesIso R).hom = (S.homologyData.left.map R).cyclesIso.hom ≫
        R.map S.homologyData.left.cyclesIso.inv := by
      rw [ShortComplex.LeftHomologyData.mapCyclesIso_eq S.homologyData.left]; rfl
    have h3 := (S.homologyData.left.map R).homologyπ_comp_homologyIso_hom
    have h4 := S.homologyData.left.π_comp_homologyIso_inv
    rw [h1, h2]
    erw [reassoc_of% h3]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    congr 1
    exact (R.map_comp _ _).symm.trans ((congrArg R.map h4).trans (R.map_comp _ _))
  rw [(rationalToComplexBettiCoefficients X).2.2.1 m] at hj
  set P := singularCoefficientChange (algebraMap ℚ ℂ) X
  have hval := P.2.1
  have hjdef := P.2.2 m
  rw [hjdef] at hj
  rw [← hx, ← hy] at hj
  have hA : LQ.homologyπ m ≫ P.1.2 m =
      (HomologicalComplex.cyclesMap P.1.1 m ≫ ((LC.sc m).mapCyclesIso R).hom) ≫
        R.map ((LC.sc m).homologyπ) := by
    rw [hjdef]
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (eq_whisker
      (HomologicalComplex.homologyπ_naturality P.1.1 m) _).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (whisker_eq _ (hgen (LC.sc m))).trans ?_
    exact (Category.assoc _ _ _).symm
  have hB : (HomologicalComplex.cyclesMap P.1.1 m ≫ ((LC.sc m).mapCyclesIso R).hom) ≫
        R.map ((LC.sc m).iCycles) = LQ.iCycles m ≫ P.1.1.f m := by
    refine (Category.assoc _ _ _).trans ?_
    refine (whisker_eq _
      (ShortComplex.mapCyclesIso_hom_iCycles (LC.sc m) R)).trans ?_
    exact HomologicalComplex.cyclesMap_i P.1.1 m
  have h1 := (congrArg (fun f => f.hom x) hA).symm.trans hj
  set c' : (LC.sc m).cycles :=
    (HomologicalComplex.cyclesMap P.1.1 m ≫ ((LC.sc m).mapCyclesIso R).hom).hom x
    with hc'
  have h2 : (LC.sc m).homologyπ.hom c' = (LC.sc m).homologyπ.hom y := h1
  have hπι := ShortComplex.homology_π_ι (LC.sc m)
  have h3 : (LC.sc m).pOpcycles.hom ((LC.sc m).iCycles.hom c') =
      (LC.sc m).pOpcycles.hom ((LC.sc m).iCycles.hom y) := by
    have e1 := congrArg (fun f => f.hom c') hπι
    have e2 := congrArg (fun f => f.hom y) hπι
    exact e1.symm.trans ((congrArg (LC.sc m).homologyι.hom h2).trans e2)
  rw [ShortComplex.moduleCat_pOpcycles_eq_iff] at h3
  obtain ⟨v₀, hv₀⟩ := h3
  have hic : (LC.sc m).iCycles.hom c' = (P.1.1.f m).hom (LQ.iCycles m x) :=
    congrArg (fun f => f.hom x) hB
  rw [hic] at hv₀
  let Ev : (((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℂ (ULift ℂ))).X m ⟶
      ModuleCat.of ℂ (ULift ℂ)) → ℂ := fun g =>
    z₀.sum (fun σ c => (c : ℂ) *
      (((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℂ (ULift ℂ))
        ((TopCat.toSSetObjEquiv X (.op (SimplexCategory.mk m))).symm σ) ≫ g).hom
          (ULift.up 1)).down)
  have hEv_sub : ∀ a b, Ev (a - b) = Ev a - Ev b := by
    intro a b
    simp only [Ev, Preadditive.comp_sub, ModuleCat.hom_sub, LinearMap.sub_apply, ULift.sub_down,
      mul_sub, Finsupp.sum_sub]
  have hEv_val : ∀ g, Ev ((P.1.1.f m).hom g) =
      ((z₀.sum (fun σ c => (c : ℚ) *
        (((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℚ (ULift ℚ))
          ((TopCat.toSSetObjEquiv X (.op (SimplexCategory.mk m))).symm σ) ≫ g).hom
            (ULift.up 1)).down) : ℚ) : ℂ) := by
    intro g
    simp only [Ev, Finsupp.sum]
    push_cast
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    exact (hval _ g _).trans (eq_ratCast (algebraMap ℚ ℂ) _)
  let A : LC.X m := (P.1.1.f m).hom ((LQ.iCycles m).hom x)
  let B : LC.X m := (LC.sc m).f.hom v₀
  have hy' : (LC.iCycles m).hom y = A - B := by
    have hw' : B = A - (LC.iCycles m).hom y := hv₀
    rw [hw']
    exact (sub_sub_cancel A _).symm
  have hB0 : Ev B = 0 := by
    have key : ∀ (k : ℕ) (z' : C(Convexity.StdSimplex ℝ (Fin (k + 1)), ComplexPoint Y) →₀ ℤ),
        IsIntegralSingularCycle (ComplexPoint Y) k z' →
        ∀ i (v : LC.X i),
          z'.sum (fun σ c => (c : ℂ) *
            (((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℂ (ULift ℂ))
              ((TopCat.toSSetObjEquiv X (.op (SimplexCategory.mk k))).symm σ) ≫
                (LC.d i k).hom v).hom (ULift.up 1)).down) = 0 := by
      intro k z' hz' i v
      by_cases hi : i + 1 = k
      · cases k with
        | zero => omega
        | succ k' =>
          have hi_eq : i = k' := by omega
          subst i
          have hz'' : (z'.sum fun σ c => c • ∑ j : Fin (k' + 2), (-1 : ℤ) ^ j.val •
              Finsupp.single ((TopCat.toSSetObjEquiv X (.op (SimplexCategory.mk k')))
                ((TopCat.toSSet.obj X).δ j ((TopCat.toSSetObjEquiv X
                  (.op (SimplexCategory.mk (k' + 1)))).symm σ))) (1 : ℤ)) = 0 := hz'
          let v' : C(Convexity.StdSimplex ℝ (Fin (k' + 1)), X) → ℂ := fun τ =>
            (((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℂ (ULift ℂ))
              ((TopCat.toSSetObjEquiv X (.op (SimplexCategory.mk k'))).symm τ) ≫ v).hom
                (ULift.up 1)).down
          have hL := congrArg (Finsupp.linearCombination ℤ v') hz''
          simp only [map_finsuppSum, map_sum, map_zsmul, Finsupp.linearCombination_single,
            map_zero, one_smul] at hL
          refine Eq.trans ?_ hL
          simp only [Finsupp.sum]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [zsmul_eq_mul]
          congr 1
          have hd := SSet.ιChainComplex_d (TopCat.toSSet.obj X) (ModuleCat.of ℂ (ULift ℂ))
            (n := k') ((TopCat.toSSetObjEquiv X (.op (SimplexCategory.mk (k' + 1)))).symm σ)
          change ((((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℂ (ULift ℂ))
            ((TopCat.toSSetObjEquiv X (.op (SimplexCategory.mk (k' + 1)))).symm σ) ≫
              ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℂ (ULift ℂ))).d (k' + 1) k') ≫ v).hom
                (ULift.up 1)).down = _
          rw [hd]
          erw [Preadditive.sum_comp]
          simp only [ModuleCat.hom_sum, LinearMap.sum_apply]
          change ULift.moduleEquiv (R := ℂ) _ = _
          rw [map_sum]
          simp only [ULift.moduleEquiv_apply, v', Equiv.symm_apply_apply]
          refine Finset.sum_congr rfl fun j _ => ?_
          erw [Preadditive.zsmul_comp, ModuleCat.hom_zsmul, LinearMap.smul_apply]
          rfl
      · have h0 : LC.d i k = 0 := LC.shape _ _ hi
        rw [h0]
        refine Finset.sum_eq_zero fun σ _ => ?_
        exact mul_zero _
    exact key m z₀ hz₀ _ v₀
  refine ((congrArg Ev hy').trans ((hEv_sub A B).trans ?_) : _)
  rw [hB0, sub_zero]
  exact hEv_val _

end HodgeAtoms
