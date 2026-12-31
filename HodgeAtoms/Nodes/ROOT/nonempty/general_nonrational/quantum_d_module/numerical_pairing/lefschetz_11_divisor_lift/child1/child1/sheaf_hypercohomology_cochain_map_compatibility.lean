module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.singular_to_sheaf
public import Other.AlgebraicGeometry.Cohomology.SingularComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.child1.child1.integral_to_rational_sheaf_cochain_presheaf_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.child1.child1.sheaf_hypercohomology_cochain_map_compatibility_integral_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.child1.child1.sheaf_hypercohomology_cochain_map_compatibility_integral_cocycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.child1.child1.sheaf_hypercohomology_cochain_map_compatibility_integral_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.child1.child1.sheaf_hypercohomology_cochain_map_compatibility_rational_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.child1.child1.sheaf_hypercohomology_cochain_map_compatibility_raw_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.child1.child1.analytic_additive_sheaf_instances
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_constant_sheaf_complexification_equiv.coefficient_map_compatibility.rational_singular_global_sections

public section

open CategoryTheory TopologicalSpace
open AlgebraicTopology.Singular
open AlgebraicGeometry.ComplexPoint CochainComplex.HomComplex
open scoped Manifold ContDiff

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Naturality of the rational sheaf comparison: the composite from integral singular cohomology
through the integral singular-to-sheaf comparison, the change of constant-sheaf coefficients
along `ℤ → ℚ`, and the rational constant-sheaf-to-singular-cochain-hypercohomology comparison
equals the composite through the ordinary-to-global-raw comparisons at `ℤ` and `ℚ`, the homology
map induced by the degreewise coefficient extension `θ`, and the inverse of the
hypercohomology-to-ordinary-cohomology comparison. The common target is rational
singular-cochain hypercohomology. -/
@[blueprint "sheaf_hypercohomology_cochain_map_compatibility"]
theorem sheafHypercohomologyCochainMapCompatibility
    (X : Over (AlgebraicGeometry.Spec ↧ℂ)) (n : ℕ)
    [AlgebraicGeometry.IsIntegral X.left] [AlgebraicGeometry.Smooth X.hom]
    [AlgebraicGeometry.SmoothOfRelativeDimension n X.hom]
    [T2Space (AlgebraicGeometry.ComplexPoint X)]
    [SecondCountableTopology (AlgebraicGeometry.ComplexPoint X)]
    [CompactSpace (AlgebraicGeometry.ComplexPoint X)]
    [∀ U : Opens (AlgebraicGeometry.ComplexPoint X), ParacompactSpace U]
    (k : ℕ)
    (θ : singularCochainPresheafComplex ℤ
      (TopCat.of (AlgebraicGeometry.ComplexPoint X)) ⟶
      singularCochainPresheafComplex ℚ (TopCat.of (AlgebraicGeometry.ComplexPoint X)))
    (hdegree : ∀ (j : ℕ) (U : (Opens (AlgebraicGeometry.ComplexPoint X))ᵒᵖ)
        (f : OpenCochains ℤ (TopCat.of (AlgebraicGeometry.ComplexPoint X)) U j),
      (θ.f j).app U f =
        ((HodgeAtoms.integralToRationalSheafCochainPresheafMap
          (TopCat.of (AlgebraicGeometry.ComplexPoint X))).f j).app U f)
    (hsquare :
      (CochainComplex.single₀ (TopCat.Sheaf AddCommGrpCat
        (TopCat.of (AlgebraicGeometry.ComplexPoint X)))).map
          ((TopCat.Sheaf.constantFunctor
            (TopCat.of (AlgebraicGeometry.ComplexPoint X))).map
              (AddCommGrpCat.ofHom (Int.castRingHom ℚ).toAddMonoidHom)) ≫
        AlgebraicTopology.Singular.constantsToSingularCochainSheafComplex ℚ
          (TopCat.of (AlgebraicGeometry.ComplexPoint X)) =
      AlgebraicTopology.Singular.constantsToSingularCochainSheafComplex ℤ
        (TopCat.of (AlgebraicGeometry.ComplexPoint X)) ≫
        ((presheafToSheaf (Opens.grothendieckTopology
          (TopCat.of (AlgebraicGeometry.ComplexPoint X))) AddCommGrpCat).mapHomologicalComplex
            (ComplexShape.up ℕ)).map θ)
    (x : AlgebraicTopology.Singular.Cohomology ℤ
      (TopCat.of (AlgebraicGeometry.ComplexPoint X)) k) :
    let T := TopCat.of (AlgebraicGeometry.ComplexPoint X)
    letI : HasExt.{0} (TopCat.Sheaf AddCommGrpCat.{0} T) := inferInstance
    let F := (((evaluation (Opens T)ᵒᵖ AddCommGrpCat).obj (.op ⊤)).mapHomologicalComplex
      (ComplexShape.up ℕ)).map θ
    AlgebraicGeometry.ComplexPoint.rationalCohomologySingularCochainAddEquiv X k
      (CategoryTheory.Sheaf.H.map.{0} ((TopCat.Sheaf.constantFunctor T).map
        (AddCommGrpCat.ofHom (Int.castRingHom ℚ).toAddMonoidHom)) k
        (Abelian.Ext.chgUniv.{0}
          (HodgeAtoms.SheafSingular.singularToConstantSheafCohomology
            n (AlgebraicGeometry.ComplexPoint X) k x))) =
    (AlgebraicGeometry.ComplexPoint.rationalSingularCochainHypercohomologyAddEquivCohomology
      X k).symm
      ((AlgebraicTopology.Singular.ordinarySingularCohomologyEquivGlobalRaw ℚ T k).symm
        ((HomologicalComplex.homologyMap F k).hom
          ((AlgebraicTopology.Singular.ordinarySingularCohomologyEquivGlobalRaw ℤ T k) x))) := by
  dsimp only
  letI : HasDerivedCategory (AnalyticAdditiveSheaf X) :=
    HodgeAtoms.analyticAdditiveSheafHasDerivedCategory
  letI : HasExt.{0} (AnalyticAdditiveSheaf X) :=
    HodgeAtoms.analyticAdditiveSheafHasExt
  let T : TopCat.{0} := TopCat.of (AlgebraicGeometry.ComplexPoint X)
  let m : ℤ := k
  let β : Sheaf.H.{0} ((TopCat.Sheaf.constantFunctor T).obj (AddCommGrpCat.of ℤ)) k :=
    Abelian.Ext.chgUniv.{0}
      (HodgeAtoms.SheafSingular.singularToConstantSheafCohomology
        n (AlgebraicGeometry.ComplexPoint X) k x)
  let v := (AlgebraicTopology.Singular.ordinarySingularCohomologyEquivGlobalRaw ℤ T k) x
  let G := TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor T
  letI : G.Additive :=
    (fun (Y : TopCat.{0}) => (inferInstance :
      (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y).Additive)) T
  let FW := TopCat.Sheaf.forget AddCommGrpCat T
  let EW := (evaluation (Opens T)ᵒᵖ AddCommGrpCat).obj (.op ⊤)
  letI : FW.Additive :=
    (fun (Y : TopCat.{0}) => (inferInstance :
      (TopCat.Sheaf.forget AddCommGrpCat.{0} Y).Additive)) T
  letI : EW.Additive :=
    (fun (Y : TopCat.{0}) => (inferInstance :
      ((evaluation (Opens Y)ᵒᵖ AddCommGrpCat).obj (.op ⊤)).Additive)) T
  let eComp : FW ⋙ EW ≅ G := Iso.refl _
  let A := TopCat.Sheaf.integerConstantSingleComplex T
  let S := singularCochainSheafComplexInt X ℤ
  let eΓ : TopCat.Sheaf.globalSectionsComplexInt T S ≅
      (globalSingularCochainSheafComplex ℤ T).extend ComplexShape.embeddingUpNat :=
    HomologicalComplex.mapExtendCanonicalIso G (singularCochainSheafComplex ℤ T)
        ComplexShape.embeddingUpNat ≪≫
      (ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat).mapIso
        ((Functor.mapHomologicalComplexCompIso eComp (ComplexShape.up ℕ)).app
          (singularCochainSheafComplex ℤ T)).symm
  let hZ := (globalSingularCochainSheafComplex ℤ T).extendHomologyIso
    ComplexShape.embeddingUpNat (j := k) rfl
  let cls : CohomologyClass A S m :=
    homologyAddEquiv A S m
      ((HomologicalComplex.homologyMapIso
        (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections T S) m).symm.addCommGroupIsoToAddEquiv
        ((HomologicalComplex.homologyMapIso eΓ m).symm.addCommGroupIsoToAddEquiv
          (hZ.symm.addCommGroupIsoToAddEquiv
            ((HomologicalComplex.homologyMap
              (topOpenToGlobalSingularCochainSheafComplex ℤ T) k).hom v))))
  obtain ⟨z, hz⟩ := CohomologyClass.mk_surjective (K := A) (L := S) (n := m) cls
  obtain ⟨ξ, hξinv, hξarrow⟩ :=
    sheafHypercohomologyCochainMapCompatibility_integralArrow X k β
  let C := AnalyticAdditiveSheaf X
  let Q := DerivedCategory.Q (C := C)
  let u := constantIntegerSheafComplexIntIsoSingle X
  let a := constantsToSingularCochainComplexInt X ℤ
  let ε := u.inv ≫ a
  let ι : (TopCat.Sheaf.constantFunctor T).obj (AddCommGrpCat.of (ULift.{0} ℤ)) ⟶
        (TopCat.Sheaf.constantFunctor T).obj (AddCommGrpCat.of ℤ) :=
    (TopCat.Sheaf.constantFunctor T).map
      (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso.hom
  let p := Q.map ((CochainComplex.singleFunctor C 0).map ι)
  let η := hypercohomologyMap X a m ξ
  have hCocycle :=
    sheafHypercohomologyCochainMapCompatibility_integralCocycleSpecified X n k x z hz
  have hRep : Q.map u.inv ≫ hypercohomologyAddEquivDerived X S m η =
      ShiftedHom.map (Cocycle.equivHomShift.symm z) Q := by
    apply (cancel_epi p).mp
    exact hξarrow.symm.trans hCocycle
  let gNat := ((presheafToSheaf (Opens.grothendieckTopology T) AddCommGrpCat).mapHomologicalComplex
    (ComplexShape.up ℕ)).map θ
  let g := HomologicalComplex.extendMap gNat ComplexShape.embeddingUpNat
  have hRatEval :=
    sheafHypercohomologyCochainMapCompatibility_rationalEvaluation X S (k : ℤ) η z g hRep
  let y := HomologicalComplex.homologyMap
      (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections T S).hom m
      ((homologyAddEquiv A S m).symm (CohomologyClass.mk z))
  have hPremise :=
    sheafHypercohomologyCochainMapCompatibility_integralEvaluation X k v z hz
  have hRaw :=
    sheafHypercohomologyCochainMapCompatibility_rawTransport X k θ y v hPremise
  let fcast := (TopCat.Sheaf.constantFunctor T).map
    (AddCommGrpCat.ofHom (Int.castRingHom ℚ).toAddMonoidHom)
  have hmapEq : HomologicalComplex.extendMap ((CochainComplex.single₀ C).map fcast)
        ComplexShape.embeddingUpNat ≫
        rationalToSingularCochainComplexInt X = a ≫ g := by
    show HomologicalComplex.extendMap ((CochainComplex.single₀ C).map fcast)
          ComplexShape.embeddingUpNat ≫
          HomologicalComplex.extendMap (constantsToSingularCochainSheafComplex ℚ T)
            ComplexShape.embeddingUpNat =
        HomologicalComplex.extendMap (constantsToSingularCochainSheafComplex ℤ T)
          ComplexShape.embeddingUpNat ≫
          HomologicalComplex.extendMap gNat ComplexShape.embeddingUpNat
    rw [← HomologicalComplex.extendMap_comp, ← HomologicalComplex.extendMap_comp]
    congr 1
  have hRat : rationalCohomologySingularCochainAddEquiv X k
        (CategoryTheory.Sheaf.H.map.{0} fcast k β) =
      hypercohomologyMap X g (k : ℤ) η := by
    calc rationalCohomologySingularCochainAddEquiv X k
          (CategoryTheory.Sheaf.H.map.{0} fcast k β)
        = hypercohomologyMap X (rationalToSingularCochainComplexInt X) m
            ((hypercohomologyAddEquivConstantCohomology ℚ X k).symm
              (CategoryTheory.Sheaf.H.map.{0} fcast k β)) :=
          rationalCohomologySingularCochainAddEquiv_apply X k _
      _ = hypercohomologyMap X (rationalToSingularCochainComplexInt X) m
            (hypercohomologyMap X
              (HomologicalComplex.extendMap ((CochainComplex.single₀ C).map fcast)
                ComplexShape.embeddingUpNat) m ξ) := by
          rw [hξinv fcast]
      _ = hypercohomologyMap X
            (HomologicalComplex.extendMap ((CochainComplex.single₀ C).map fcast)
              ComplexShape.embeddingUpNat ≫ rationalToSingularCochainComplexInt X) m ξ := by
          exact (hypercohomologyMap_comp_apply (X := X) _ _ m ξ).symm
      _ = hypercohomologyMap X (a ≫ g) m ξ := by
          exact congrArg (fun φ => hypercohomologyMap X φ m ξ) hmapEq
      _ = hypercohomologyMap X g m η := by
          exact hypercohomologyMap_comp_apply (X := X) a g m ξ
  haveI : QuasiIso (topOpenToGlobalSingularCochainSheafComplex ℚ T) :=
    topOpenToGlobalSingularCochainSheafComplex_quasiIso_univ ℚ T
  have htInj : ∀ {a b : (globalRawSingularCochainComplex ℚ T).homology k},
      HomologicalComplex.homologyMap (topOpenToGlobalSingularCochainSheafComplex ℚ T) k a =
        HomologicalComplex.homologyMap (topOpenToGlobalSingularCochainSheafComplex ℚ T) k b →
      a = b := by
    intro a b hab
    apply (asIso (HomologicalComplex.homologyMap
      (topOpenToGlobalSingularCochainSheafComplex ℚ T) k)).addCommGroupIsoToAddEquiv.injective
    simp only [Iso.addCommGroupIsoToAddEquiv_apply]
    exact hab
  let eQ := HomologicalComplex.mapExtendCanonicalIso G (singularCochainSheafComplex ℚ T)
    ComplexShape.embeddingUpNat
  let hQ := (globalSingularCochainSheafComplex ℚ T).extendHomologyIso
    ComplexShape.embeddingUpNat (j := k) rfl
  apply (rationalSingularCochainHypercohomologyAddEquivCohomology X k).injective
  apply (ordinarySingularCohomologyEquivGlobalRaw ℚ
    (TopCat.of (AlgebraicGeometry.ComplexPoint X)) k).injective
  apply htInj
  have hTrans : (rationalSingularCochainHypercohomologyAddEquivCohomology X k)
        (rationalCohomologySingularCochainAddEquiv X k
          (CategoryTheory.Sheaf.H.map.{0} fcast k β)) =
      rationalCohomologyAddEquivSingularCohomology X k
        (CategoryTheory.Sheaf.H.map.{0} fcast k β) := rfl
  rw [hTrans]
  simp only [AddEquiv.apply_symm_apply]
  rw [HodgeAtoms.TwistInvariance.rationalCohomologyAddEquivSingularCohomology_globalSections
    X k (CategoryTheory.Sheaf.H.map.{0} fcast k β), hRat]
  exact Eq.trans
    (congrArg (fun y => hQ.hom (HomologicalComplex.homologyMap eQ.hom (k : ℤ) y)) hRatEval)
    hRaw
