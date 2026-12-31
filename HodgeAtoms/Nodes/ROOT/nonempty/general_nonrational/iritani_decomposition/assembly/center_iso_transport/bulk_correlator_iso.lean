module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.bulk_correlator_insertion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.cochain_naturality
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api.rational_naturality
public import HodgeAtoms.Nodes.def.singular_cohomology_coefficient_change.ulift_comparison
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso.api

public section

noncomputable section
open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

/-- Complexified rational cohomology insertions are natural for a compatible isomorphism
of smooth projective complex varieties. -/
theorem bulkCorrelatorInsertion_iso_pullback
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
        (Over.homMk e.hom he : Y.over ⟶ Y'.over))) (φ i))
    (t : J) :
    let eTop : TopCat.of Y.analyticPoint ⟶ TopCat.of Y'.analyticPoint :=
      complexAnalytification.map (Over.homMk e.hom he : Y.over ⟶ Y'.over)
    let eTauC : (DirectSum ℕ (fun r =>
        ↥((TopCat.of (ComplexPoint Y'.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r))) →ₗ[ℂ]
      (DirectSum ℕ (fun r =>
        ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r))) :=
      DirectSum.lmap (fun r => (TopCat.singularCohomologyMap
        (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) eTop r).hom)
    bulkCorrelatorInsertion Y φ' t = eTauC (bulkCorrelatorInsertion Y' φ t) := by
  intro eTop eTauC
  obtain ⟨hULiftHomNat, hULiftInvNat, hActualULiftNat, hCoeffNat⟩ :=
    singularCochainULift_and_coeffChange_naturality Y Y' e he
  let TY : TopCat := TopCat.of (ComplexPoint Y.over)
  let TY' : TopCat := TopCat.of (ComplexPoint Y'.over)
  let comp (W : SmoothProjectiveComplexVariety) (r : ℕ) :
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint W.over)) r →+
        ↥((TopCat.of (ComplexPoint W.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r) :=
    (actualComplexPointSingularCohomologyULiftIso W.over ℂ r).hom.hom.toAddMonoidHom.comp
      (((rationalToComplexBettiCoefficients (TopCat.of (ComplexPoint W.over))).1.2.1 r).hom.toAddMonoidHom.comp
        ((actualComplexPointSingularCohomologyULiftIso W.over ℚ r).inv.hom.toAddMonoidHom.comp
          (cochainModelComparison ℚ (TopCat.of (ComplexPoint W.over)) r).hom.hom.toAddMonoidHom))
  have hdeg : ∀ (r : ℕ) (a : Singular.Cohomology ℚ TY' r),
      comp Y r (Singular.cohomologyMap ℚ r eTop a) =
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) eTop r).hom (comp Y' r a) := by
    intro r a
    -- Step 1: cochain model comparison
    have h1 := rationalCochainModelComparison_naturality r eTop a
    -- Step 2: rational ULift inverse naturality
    have h2 := hULiftInvNat ℚ eTop r
      ((cochainModelComparison ℚ TY' r).hom a)
    -- Step 3: complex coefficients naturality
    have h3 := hCoeffNat r
      (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) r).mapIso
        (singularCochainULiftIso ℚ TY').1).inv.hom
        ((cochainModelComparison ℚ TY' r).hom a))
    -- Step 4: complex ULift holomorphic map naturality
    have h4 := ConcreteCategory.congr_hom (hULiftHomNat ℂ eTop r)
      ((complexCoefficients (ComplexPoint Y'.over) r).1.1
        (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) r).mapIso
          (singularCochainULiftIso ℚ TY').1).inv.hom
          ((cochainModelComparison ℚ TY' r).hom a)))
    dsimp only [comp]
    rw [actualComplexPointSingularCohomologyULiftIso_eq_mapIso Y.over ℚ r,
        actualComplexPointSingularCohomologyULiftIso_eq_mapIso Y'.over ℚ r,
        actualComplexPointSingularCohomologyULiftIso_eq_mapIso Y.over ℂ r,
        actualComplexPointSingularCohomologyULiftIso_eq_mapIso Y'.over ℂ r]
    change ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) r).mapIso
          (singularCochainULiftIso ℂ TY).1).hom.hom
        (((complexCoefficients (ComplexPoint Y.over) r).1.1)
          (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) r).mapIso
            (singularCochainULiftIso ℚ TY).1).inv.hom
            ((cochainModelComparison ℚ TY r).hom (Singular.cohomologyMap ℚ r eTop a)))) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) eTop r).hom
        (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) r).mapIso
          (singularCochainULiftIso ℂ TY').1).hom.hom
          (((complexCoefficients (ComplexPoint Y'.over) r).1.1)
            (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) r).mapIso
              (singularCochainULiftIso ℚ TY').1).inv.hom
              ((cochainModelComparison ℚ TY' r).hom a))))
    rw [show (cochainModelComparison ℚ TY r).hom (Singular.cohomologyMap ℚ r eTop a) =
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
          (M := ModuleCat.of ℚ ℚ) eTop r).hom ((cochainModelComparison ℚ TY' r).hom a) from h1]
    rw [← h2]
    rw [← h3]
    exact h4
  have hextend_nat : ∀ x : DirectSum ℕ (fun r =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y'.over)) r),
      DirectSum.map (fun r => comp Y r)
          (DirectSum.lmap (fun r => Singular.cohomologyMap ℚ r eTop) x) =
        eTauC (DirectSum.map (fun r => comp Y' r) x) := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => simp
    | of r a =>
        simp only [DirectSum.lmap_of, DirectSum.map_of]
        rw [show eTauC = DirectSum.lmap (fun r =>
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) eTop r).hom) from rfl]
        simp only [DirectSum.lmap_of]
        exact congrArg (DirectSum.of _ r) (hdeg r a)
    | add x y hx hy => simp [hx, hy]
  have hbulkY : bulkCorrelatorInsertion Y φ' t =
      DirectSum.map (fun r => comp Y r) (φ' t) := by
    unfold bulkCorrelatorInsertion
    rfl
  have hbulkY' : bulkCorrelatorInsertion Y' φ t =
      DirectSum.map (fun r => comp Y' r) (φ t) := by
    unfold bulkCorrelatorInsertion
    rfl
  rw [hbulkY, hbulkY', hφrel t]
  change DirectSum.map (fun r => comp Y r)
      (DirectSum.lmap (fun r => Singular.cohomologyMap ℚ r eTop) (φ t)) =
    eTauC (DirectSum.map (fun r => comp Y' r) (φ t))
  exact hextend_nat (φ t)

/-- The degree-two rational-to-complex singular cohomology comparison used in the
center divisor pairing is natural for a compatible isomorphism. -/
theorem singularCohomology2_iso_pullback
    (Y Y' : SmoothProjectiveComplexVariety)
    (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap)
    (a : Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y'.over)) 2) :
    let eTop : TopCat.of Y.analyticPoint ⟶ TopCat.of Y'.analyticPoint :=
      complexAnalytification.map (Over.homMk e.hom he : Y.over ⟶ Y'.over)
    let TY : TopCat := TopCat.of (ComplexPoint Y.over)
    let TY' : TopCat := TopCat.of (ComplexPoint Y'.over)
    (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℂ TY).1 2).hom.hom
      ((complexCoefficients (ComplexPoint Y.over) 2).1.1
        ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ TY).1 2).inv.hom
          ((cochainModelComparison ℚ TY 2).hom (Singular.cohomologyMap ℚ 2 eTop a)))) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) eTop 2).hom
        ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℂ TY').1 2).hom.hom
          ((complexCoefficients (ComplexPoint Y'.over) 2).1.1
            ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ TY').1 2).inv.hom
              ((cochainModelComparison ℚ TY' 2).hom a)))) := by
  intro eTop TY TY'
  obtain ⟨hULiftHomNat, hULiftInvNat, hActualULiftNat, hCoeffNat⟩ :=
    singularCochainULift_and_coeffChange_naturality Y Y' e he
  have h1 := rationalCochainModelComparison_naturality 2 eTop a
  have h2 := hULiftInvNat ℚ eTop 2 ((cochainModelComparison ℚ TY' 2).hom a)
  have h3 := hCoeffNat 2
    (((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ TY').1 2).inv.hom)
      ((cochainModelComparison ℚ TY' 2).hom a))
  have h4 := ConcreteCategory.congr_hom (hULiftHomNat ℂ eTop 2)
    ((complexCoefficients (ComplexPoint Y'.over) 2).1.1
      ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ TY').1 2).inv.hom
        ((cochainModelComparison ℚ TY' 2).hom a)))
  let F := (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℂ TY).1 2).hom.hom
  let G := (complexCoefficients (ComplexPoint Y.over) 2).1.1
  let I := (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ TY).1 2).inv.hom
  exact (congrArg (fun z => F (G (I z))) h1).trans
    ((congrArg (fun z => F (G z)) h2.symm).trans ((congrArg F h3.symm).trans h4))

end HodgeAtoms
