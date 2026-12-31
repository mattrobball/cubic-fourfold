module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.hodge_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.cochain_naturality
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api.rational_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.total_betti_coefficient_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso.api

public section

set_option linter.style.haveILetI false

noncomputable section
open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

/-- Pullback of the extended complex Poincaré basis along a compatible isomorphism. -/
theorem quantumPoincareBasis_iso_pullback
    (Y Y' : SmoothProjectiveComplexVariety)
    (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap)
    {J : Type} [Fintype J] [DecidableEq J]
    (φ : Module.Basis J ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y'.over)) n)))
    (φ' : Module.Basis J ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)))
    (hφrel : ∀ i, φ' i = DirectSum.lmap
      (fun n => Singular.cohomologyMap ℚ n (complexAnalytification.map
        (Over.homMk e.hom he : Y.over ⟶ Y'.over))) (φ i)) :
    let eTop : TopCat.of Y.analyticPoint ⟶ TopCat.of Y'.analyticPoint :=
      complexAnalytification.map (Over.homMk e.hom he : Y.over ⟶ Y'.over)
    let eBetti : (DirectSum ℕ (fun n =>
      Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y'.over)) n)) →ₗ[ℂ]
      (DirectSum ℕ (fun n =>
      Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)) :=
      DirectSum.lmap (fun n => Singular.cohomologyMap ℂ n eTop)
    ∀ i, (quantumPoincareBasis Y φ').1 i = eBetti ((quantumPoincareBasis Y' φ).1 i) := by
  intro eTop eBetti
  let TY : TopCat := TopCat.of Y.analyticPoint
  let TY' : TopCat := TopCat.of Y'.analyticPoint
  let HQs (W : SmoothProjectiveComplexVariety) (n : ℕ) : Type :=
    ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
      (ModuleCat.of ℚ (ULift.{0} ℚ)) n).obj (Opposite.op (TopCat.of W.analyticPoint)))
  let HC (W : SmoothProjectiveComplexVariety) (n : ℕ) : Type :=
    ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj (Opposite.op (TopCat.of W.analyticPoint)))
  letI hmodQ : ∀ (W : SmoothProjectiveComplexVariety) (n : ℕ), Module ℚ (HC W n) :=
    fun W n => Module.compHom (HC W n) (algebraMap ℚ ℂ)
  let eBettiQ : (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y'.over)) n)) →ₗ[ℚ]
      (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)) :=
    DirectSum.lmap (fun n => Singular.cohomologyMap ℚ n eTop)
  let eULiftQ : (DirectSum ℕ (fun n => HQs Y' n)) →ₗ[ℚ] DirectSum ℕ (fun n => HQs Y n) :=
    DirectSum.lmap (fun n =>
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ (ULift.{0} ℚ)) (k := ℚ)
        (M := ModuleCat.of ℚ (ULift.{0} ℚ)) eTop n).hom)
  let eULiftC : (DirectSum ℕ (fun n => HC Y' n)) →ₗ[ℂ] DirectSum ℕ (fun n => HC Y n) :=
    DirectSum.lmap (fun n =>
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ)) (k := ℂ)
        (M := ModuleCat.of ℂ (ULift.{0} ℂ)) eTop n).hom)
  let liftComp (W : SmoothProjectiveComplexVariety) (n : ℕ) :
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint W.over)) n →ₗ[ℚ] HQs W n :=
    ((actualComplexPointSingularCohomologyULiftIso W.over ℚ n).symm.hom.hom).comp
      (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
        (bettiHcCochainIso ℚ (TopCat.of W.analyticPoint)).symm).hom.hom)
  let liftQ (W : SmoothProjectiveComplexVariety) :
      (DirectSum ℕ (fun n =>
        Singular.Cohomology ℚ (TopCat.of (ComplexPoint W.over)) n)) →ₗ[ℚ]
      DirectSum ℕ (fun n => HQs W n) :=
    (DirectSum.congrLinearEquiv fun k : ℕ =>
      let rawToTauCeti :=
        (HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) k).mapIso
          (bettiHcCochainIso ℚ (TopCat.of W.analyticPoint)).symm
      rawToTauCeti.toLinearEquiv.trans
        (actualComplexPointSingularCohomologyULiftIso W.over ℚ k).symm.toLinearEquiv).toLinearMap
  have hLiftQ_lmap : ∀ (W : SmoothProjectiveComplexVariety),
      liftQ W = DirectSum.lmap (fun n => liftComp W n) := by
    intro W
    dsimp only [liftQ]
    rw [DirectSum.congrLinearEquiv_toLinearMap]
    rfl
  have hActualQeq : ∀ (W : SmoothProjectiveComplexVariety) (n : ℕ),
      (actualComplexPointSingularCohomologyULiftIso W.over ℚ n) =
        (HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℚ (TopCat.of W.analyticPoint)).1 := by
    intro W n
    exact actualComplexPointSingularCohomologyULiftIso_eq_mapIso W.over ℚ n
  have hLiftComp_nat : ∀ (n : ℕ) (a : Singular.Cohomology ℚ TY' n),
      liftComp Y n (Singular.cohomologyMap ℚ n eTop a) =
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ (ULift.{0} ℚ)) (k := ℚ)
          (M := ModuleCat.of ℚ (ULift.{0} ℚ)) eTop n).hom (liftComp Y' n a) := by
    intro n a
    obtain ⟨_, hULiftInvNat, _, _⟩ :=
      singularCochainULift_and_coeffChange_naturality Y Y' e he
    have hmodel : ∀ (W : SmoothProjectiveComplexVariety),
        (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
            (bettiHcCochainIso ℚ (TopCat.of W.analyticPoint)).symm).hom.hom) =
          (cochainModelComparison ℚ (TopCat.of W.analyticPoint) n).hom.hom := by
      intro W
      rw [cochainModelComparison_eq_homologyMapIso]
      rfl
    change ((actualComplexPointSingularCohomologyULiftIso Y.over ℚ n).symm.hom.hom)
        ((((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
          (bettiHcCochainIso ℚ TY).symm).hom.hom)
          (Singular.cohomologyMap ℚ n eTop a)) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ (ULift.{0} ℚ)) (k := ℚ)
        (M := ModuleCat.of ℚ (ULift.{0} ℚ)) eTop n).hom
        (((actualComplexPointSingularCohomologyULiftIso Y'.over ℚ n).symm.hom.hom)
          ((((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
            (bettiHcCochainIso ℚ TY').symm).hom.hom) a))
    rw [hmodel Y, hmodel Y']
    have hRaw := rationalCochainModelComparison_naturality n eTop a
    have hUL : (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ (ULift.{0} ℚ)) (k := ℚ)
          (M := ModuleCat.of ℚ (ULift.{0} ℚ)) eTop n).hom
          (((actualComplexPointSingularCohomologyULiftIso Y'.over ℚ n).symm.hom.hom)
            ((cochainModelComparison ℚ TY' n).hom a)) =
        ((actualComplexPointSingularCohomologyULiftIso Y.over ℚ n).symm.hom.hom)
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
            (M := ModuleCat.of ℚ ℚ) eTop n).hom
            ((cochainModelComparison ℚ TY' n).hom a)) := by
      rw [show (actualComplexPointSingularCohomologyULiftIso Y'.over ℚ n).symm =
          ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
            (singularCochainULiftIso ℚ (TopCat.of Y'.analyticPoint)).1).symm from
        congrArg Iso.symm (hActualQeq Y' n)]
      rw [show (actualComplexPointSingularCohomologyULiftIso Y.over ℚ n).symm =
          ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
            (singularCochainULiftIso ℚ (TopCat.of Y.analyticPoint)).1).symm from
        congrArg Iso.symm (hActualQeq Y n)]
      exact hULiftInvNat ℚ eTop n _
    rw [hRaw]
    exact hUL.symm
  have hLiftQ_of : ∀ (W : SmoothProjectiveComplexVariety) (n : ℕ)
      (a : Singular.Cohomology ℚ (TopCat.of (ComplexPoint W.over)) n),
      liftQ W (DirectSum.of (fun n =>
        Singular.Cohomology ℚ (TopCat.of (ComplexPoint W.over)) n) n a) =
        DirectSum.of (HQs W) n (liftComp W n a) := by
    intro W n a
    rw [hLiftQ_lmap W]
    exact DirectSum.lmap_of (f := fun n => liftComp W n) n a
  have hEULiftQ_of : ∀ (n : ℕ) (a : HQs Y' n),
      eULiftQ (DirectSum.of (HQs Y') n a) =
        DirectSum.of (HQs Y) n
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ (ULift.{0} ℚ)) (k := ℚ)
            (M := ModuleCat.of ℚ (ULift.{0} ℚ)) eTop n).hom a) := by
    intro n a
    exact DirectSum.lmap_of (f := fun n =>
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ (ULift.{0} ℚ)) (k := ℚ)
        (M := ModuleCat.of ℚ (ULift.{0} ℚ)) eTop n).hom) n a
  have hLiftQ_nat : ∀ x : DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y'.over)) n),
      liftQ Y (DirectSum.lmap (fun n => Singular.cohomologyMap ℚ n eTop) x) =
        eULiftQ (liftQ Y' x) := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => simp [liftQ, eULiftQ]
    | of n a =>
        calc
          liftQ Y (DirectSum.lmap (fun n => Singular.cohomologyMap ℚ n eTop)
              (DirectSum.of (fun n =>
                Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y'.over)) n) n a))
              = liftQ Y (DirectSum.of (fun n =>
                  Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n) n
                  (Singular.cohomologyMap ℚ n eTop a)) := by
                rw [DirectSum.lmap_of (f := fun n => Singular.cohomologyMap ℚ n eTop) n a]
          _ = DirectSum.of (HQs Y) n
                (liftComp Y n (Singular.cohomologyMap ℚ n eTop a)) := by
                exact hLiftQ_of Y n _
          _ = DirectSum.of (HQs Y) n ((TopCat.singularCohomologyMap
                (R := ModuleCat.of ℚ (ULift.{0} ℚ)) (k := ℚ)
                (M := ModuleCat.of ℚ (ULift.{0} ℚ)) eTop n).hom (liftComp Y' n a)) := by
                rw [hLiftComp_nat n a]
          _ = eULiftQ (DirectSum.of (HQs Y') n (liftComp Y' n a)) := by
                exact (hEULiftQ_of n (liftComp Y' n a)).symm
          _ = eULiftQ (liftQ Y' (DirectSum.of (fun n =>
                Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y'.over)) n) n a)) := by
                rw [hLiftQ_of Y' n a]
    | add x y hx hy => simp [hx, hy]
  have hsc_formula : ∀ (W : SmoothProjectiveComplexVariety) (z : ℂ)
      (x : DirectSum ℕ (fun n => HQs W n)),
      (smoothProjectiveTotalBettiCoefficientComparison W.over).1 (z ⊗ₜ[ℚ] x) =
        z • DirectSum.lmap
          (fun n => (complexCoefficients (ComplexPoint W.over) n).1.1) x := by
    intro W z x
    exact (smoothProjectiveTotalBettiCoefficientComparison W.over).2 z x
  have hsc_nat : ∀ x : DirectSum ℕ (fun n => HQs Y' n),
      (smoothProjectiveTotalBettiCoefficientComparison Y.over).1
          ((1 : ℂ) ⊗ₜ[ℚ] eULiftQ x) =
        eULiftC ((smoothProjectiveTotalBettiCoefficientComparison Y'.over).1
          ((1 : ℂ) ⊗ₜ[ℚ] x)) := by
    intro x
    obtain ⟨_, _, _, hCoeffNat⟩ :=
      singularCochainULift_and_coeffChange_naturality Y Y' e he
    induction x using DirectSum.induction_on with
    | zero => simp
    | of n a =>
        have hscY_of : ∀ (b : HQs Y n),
            (smoothProjectiveTotalBettiCoefficientComparison Y.over).1
              ((1 : ℂ) ⊗ₜ[ℚ] DirectSum.of (HQs Y) n b) =
            DirectSum.of (fun n => HC Y n) n
              ((complexCoefficients (ComplexPoint Y.over) n).1.1 b) := by
          intro b
          rw [hsc_formula Y 1 (DirectSum.of (HQs Y) n b)]
          simp only [one_smul]
          exact DirectSum.lmap_of (f := fun n =>
            (complexCoefficients (ComplexPoint Y.over) n).1.1) n b
        have hscY'_of : ∀ (b : HQs Y' n),
            (smoothProjectiveTotalBettiCoefficientComparison Y'.over).1
              ((1 : ℂ) ⊗ₜ[ℚ] DirectSum.of (HQs Y') n b) =
            DirectSum.of (fun n => HC Y' n) n
              ((complexCoefficients (ComplexPoint Y'.over) n).1.1 b) := by
          intro b
          rw [hsc_formula Y' 1 (DirectSum.of (HQs Y') n b)]
          simp only [one_smul]
          exact DirectSum.lmap_of (f := fun n =>
            (complexCoefficients (ComplexPoint Y'.over) n).1.1) n b
        have hULiftC_of : ∀ (b : HC Y' n),
            eULiftC (DirectSum.of (fun n => HC Y' n) n b) =
              DirectSum.of (fun n => HC Y n) n
                ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ)) (k := ℂ)
                  (M := ModuleCat.of ℂ (ULift.{0} ℂ)) eTop n).hom b) := by
          intro b
          exact DirectSum.lmap_of (f := fun n =>
            (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ)) (k := ℂ)
              (M := ModuleCat.of ℂ (ULift.{0} ℂ)) eTop n).hom) n b
        calc
          (smoothProjectiveTotalBettiCoefficientComparison Y.over).1
              ((1 : ℂ) ⊗ₜ[ℚ] eULiftQ (DirectSum.of (HQs Y') n a))
              = (smoothProjectiveTotalBettiCoefficientComparison Y.over).1
                  ((1 : ℂ) ⊗ₜ[ℚ] DirectSum.of (HQs Y) n
                    ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ (ULift.{0} ℚ))
                      (k := ℚ) (M := ModuleCat.of ℚ (ULift.{0} ℚ)) eTop n).hom a)) := by
                rw [hEULiftQ_of n a]
          _ = DirectSum.of (fun n => HC Y n) n
                ((complexCoefficients (ComplexPoint Y.over) n).1.1
                  ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ (ULift.{0} ℚ))
                    (k := ℚ) (M := ModuleCat.of ℚ (ULift.{0} ℚ)) eTop n).hom a)) := by
                exact hscY_of _
          _ = DirectSum.of (fun n => HC Y n) n
                ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ))
                  (k := ℂ) (M := ModuleCat.of ℂ (ULift.{0} ℂ)) eTop n).hom
                  ((complexCoefficients (ComplexPoint Y'.over) n).1.1 a)) := by
                rw [hCoeffNat n a]
          _ = eULiftC (DirectSum.of (fun n => HC Y' n) n
                ((complexCoefficients (ComplexPoint Y'.over) n).1.1 a)) := by
                exact (hULiftC_of _).symm
          _ = eULiftC ((smoothProjectiveTotalBettiCoefficientComparison Y'.over).1
                ((1 : ℂ) ⊗ₜ[ℚ] DirectSum.of (HQs Y') n a)) := by
                rw [hscY'_of a]
    | add x y hx hy => simp [TensorProduct.tmul_add, hx, hy]
  have hU : ∀ i, (quantumPoincareBasis Y φ').1 i =
      complexPointULiftToBetti Y.over
        ((smoothProjectiveTotalBettiCoefficientComparison Y.over).1
          ((1 : ℂ) ⊗ₜ[ℚ] liftQ Y (φ' i))) := by
    intro i
    exact quantumPoincareBasis_fst_apply Y φ' i
  have hU' : ∀ i, (quantumPoincareBasis Y' φ).1 i =
      complexPointULiftToBetti Y'.over
        ((smoothProjectiveTotalBettiCoefficientComparison Y'.over).1
          ((1 : ℂ) ⊗ₜ[ℚ] liftQ Y' (φ i))) := by
    intro i
    exact quantumPoincareBasis_fst_apply Y' φ i
  obtain ⟨_, _, hULiftToBetti, _, _, _, _, _, _⟩ := hodgeTransport_of_iso Y Y' e he
  intro i
  rw [hU i, hφrel i, hU' i]
  change complexPointULiftToBetti Y.over
      ((smoothProjectiveTotalBettiCoefficientComparison Y.over).1
        ((1 : ℂ) ⊗ₜ[ℚ] liftQ Y (DirectSum.lmap
          (fun n => Singular.cohomologyMap ℚ n eTop) (φ i)))) =
    eBetti (complexPointULiftToBetti Y'.over
      ((smoothProjectiveTotalBettiCoefficientComparison Y'.over).1
        ((1 : ℂ) ⊗ₜ[ℚ] liftQ Y' (φ i))))
  rw [hLiftQ_nat (φ i), hsc_nat (liftQ Y' (φ i))]
  exact hULiftToBetti _

end HodgeAtoms

