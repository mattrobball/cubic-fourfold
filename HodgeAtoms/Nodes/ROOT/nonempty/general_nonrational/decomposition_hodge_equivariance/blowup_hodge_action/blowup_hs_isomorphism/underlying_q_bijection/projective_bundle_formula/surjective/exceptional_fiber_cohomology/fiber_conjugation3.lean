module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology.fiber_conjugation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology.fiber_conjugation2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology.exceptional_fiber_complex_model_spec.api
public import SymplecticGeometry.Topology.VectorBundle.Orientation.Complex.Tensor
public import SymplecticGeometry.Geometry.Manifold.Projectivization.Tautological
public import SymplecticGeometry.AlgebraicTopology.Cohomology.MapComp
public import Mathlib.Topology.FiberBundle.Constructions

public section

open AlgebraicGeometry CategoryTheory Bundle

namespace HodgeAtoms

/-- Conjugation acts on the rational hyperplane class of complex projective space by
negation. -/
theorem exceptionalFiberConjugationPullback (k : ℕ) :
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
      (TopCat.ofHom ⟨TauCeti.ComplexProjectiveSpace.conjugation (k + 1),
        (TauCeti.ComplexProjectiveSpace.contMDiff_conjugation (r := 0)).continuous⟩) 2).hom
      (projectiveSpaceRationalHyperplane (k + 1)) =
      -projectiveSpaceRationalHyperplane (k + 1) := by
  classical
  let CPt : TopCat.{0} := TopCat.of (TauCeti.ComplexProjectiveSpace (k + 1))
  let PPt : TopCat.{0} := TopCat.of (Projectivization ℂ (Fin (k + 2) → ℂ))
  let gTop : CPt ⟶ PPt :=
    TopCat.ofHom (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization (k + 1)).toContinuousMap
  let CTop : CPt ⟶ CPt :=
    TopCat.ofHom ⟨TauCeti.ComplexProjectiveSpace.conjugation (k + 1),
      (TauCeti.ComplexProjectiveSpace.contMDiff_conjugation (r := 0)).continuous⟩
  let eW : CPt.singularCohomology (ModuleCat.of ℤ (ULift ℤ)) ℤ (ModuleCat.of ℤ (ULift ℤ)) 2 :=
    TauCeti.complexEulerClass (r := 0) ℂ (HodgeAtoms.weightOneLineBundle (k + 1)).Fiber
      (Module.finrank_self ℂ)
  let etwist : PPt.singularCohomology (ModuleCat.of ℤ (ULift ℤ)) ℤ (ModuleCat.of ℤ (ULift ℤ)) 2 :=
    TauCeti.complexEulerClass (r := 0) ℂ (Projectivization.twistCore (n := k + 1) 1).Fiber
      (Module.finrank_self ℂ)
  have hhcp : projectiveSpaceRationalHyperplane (k + 1) =
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
        (singularCochainULiftIso ℚ CPt).1).hom
        ((singularCoefficientChange (Int.castRingHom ℚ) CPt).1.2 2 eW) :=
    exceptionalFiberRationalHyperplane_eq k
  have hEulerW : eW = (TopCat.singularCohomologyMap gTop 2).hom etwist :=
    exceptionalFiberWeightEuler_eq_pullback k
  have hneg1 : TauCeti.complexEulerClass (r := 0) ℂ
        (Projectivization.twistCore (n := k + 1) (-1)).Fiber (Module.finrank_self ℂ) =
      -etwist := by
    have hinj : Function.Injective
        ((PPt.uliftIntegralCohomologyIso 2).hom) := by
      intro x y hxy
      have h2 := congrArg (ConcreteCategory.hom (PPt.uliftIntegralCohomologyIso 2).inv) hxy
      simpa using h2
    apply hinj
    rw [map_neg, show etwist = TauCeti.complexEulerClass (r := 0) ℂ
        (Projectivization.twistCore (n := k + 1) 1).Fiber (Module.finrank_self ℂ) from rfl,
      Projectivization.complexEulerClass_twistCore_neg_one,
      Projectivization.complexEulerClass_twistCore_one]
  have hconjEuler : (TopCat.singularCohomologyMap
        (TopCat.ofHom (exceptionalFiberProjectivizationConjugation k).toContinuousMap) 2).hom
        etwist =
      TauCeti.complexEulerClass (r := 0) ℂ
        (Projectivization.twistCore (n := k + 1) (-1)).Fiber (Module.finrank_self ℂ) := by
    obtain ⟨φ, hφcont⟩ := exceptionalFiberConjTwistEquiv k
    have h1 : TauCeti.complexEulerClass (r := 0) ℂ
          ((exceptionalFiberProjectivizationConjugation k).toContinuousMap *ᵖ
            (Projectivization.twistCore (n := k + 1) 1).Fiber)
          (Module.finrank_self ℂ) =
        (TopCat.singularCohomologyMap
          (TopCat.ofHom (exceptionalFiberProjectivizationConjugation k).toContinuousMap) 2).hom
          etwist := by
      exact TauCeti.complexEulerClass_eq_singularCohomologyMap_of_fiberwise
        (Module.finrank_self ℂ) (Module.finrank_self ℂ)
        (g := (exceptionalFiberProjectivizationConjugation k).toContinuousMap)
        (φ := fun x => ContinuousLinearEquiv.refl ℂ _)
        (Pullback.continuous_lift ℂ _ _)
    have h2 : TauCeti.complexEulerClass (r := 0) ℂ
          ((exceptionalFiberProjectivizationConjugation k).toContinuousMap *ᵖ
            (Projectivization.twistCore (n := k + 1) 1).Fiber)
          (Module.finrank_self ℂ) =
        TauCeti.complexEulerClass (r := 0) ℂ
          (Projectivization.twistCore (n := k + 1) (-1)).Fiber (Module.finrank_self ℂ) :=
      TauCeti.complexEulerClass_eq_of_fiberwise (Module.finrank_self ℂ)
        (Module.finrank_self ℂ) (φ := φ) hφcont
    rw [← h1]
    exact h2
  let ConjTop : PPt ⟶ PPt :=
    TopCat.ofHom (exceptionalFiberProjectivizationConjugation k).toContinuousMap
  have hgC : CTop ≫ gTop = gTop ≫ ConjTop := by
    ext x
    obtain ⟨v, rfl⟩ := TauCeti.ComplexProjectiveSpace.mk_surjective (k + 1) x
    show (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization (k + 1))
        (TauCeti.ComplexProjectiveSpace.conjugation (k + 1)
          (TauCeti.ComplexProjectiveSpace.mk (k + 1) v)) =
      exceptionalFiberProjectivizationConjugation k
        ((TauCeti.ComplexProjectiveSpace.homeomorphProjectivization (k + 1))
          (TauCeti.ComplexProjectiveSpace.mk (k + 1) v))
    rw [TauCeti.ComplexProjectiveSpace.homeomorphProjectivization_conjugation_mk,
      TauCeti.ComplexProjectiveSpace.homeomorphProjectivization_mk,
      exceptionalFiberProjectivizationConjugation_mk]
  have hCneg : (TopCat.singularCohomologyMap CTop 2).hom eW = -eW := by
    rw [hEulerW, ← TopCat.singularCohomologyMap_comp_apply, hgC,
      TopCat.singularCohomologyMap_comp_apply, hconjEuler, hneg1, map_neg, ← hEulerW]
  have hneg1 : ((singularCoefficientChange (Int.castRingHom ℚ) CPt).1.2 2 (-eW)) =
      -((singularCoefficientChange (Int.castRingHom ℚ) CPt).1.2 2 eW) := map_neg _ _
  have hneg2 : (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
        (singularCochainULiftIso ℚ CPt).1).hom
      (-((singularCoefficientChange (Int.castRingHom ℚ) CPt).1.2 2 eW))) =
      -(((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
        (singularCochainULiftIso ℚ CPt).1).hom
        ((singularCoefficientChange (Int.castRingHom ℚ) CPt).1.2 2 eW)) := map_neg _ _
  have hCneg' : (@TopCat.singularCohomologyMap (ModuleCat.{0} ℤ) _ _ _
      (ModuleCat.of ℤ (ULift ℤ)) ℤ _ ModuleCat.instLinear (ModuleCat.of ℤ (ULift ℤ)) _ _ CTop 2).hom
      eW = -eW := hCneg
  have hnat : (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
        (M := ModuleCat.of ℚ ℚ) CTop 2).hom
      (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
        (singularCochainULiftIso ℚ CPt).1).hom
        ((singularCoefficientChange (Int.castRingHom ℚ) CPt).1.2 2 eW)) =
    ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
      (singularCochainULiftIso ℚ CPt).1).hom
      ((singularCoefficientChange (Int.castRingHom ℚ) CPt).1.2 2
        ((@TopCat.singularCohomologyMap (ModuleCat.{0} ℤ) _ _ _
          (ModuleCat.of ℤ (ULift ℤ)) ℤ _ ModuleCat.Algebra.instLinear
          (ModuleCat.of ℤ (ULift ℤ)) _ _ CTop 2).hom eW)) :=
    ConcreteCategory.congr_hom (exceptionalFiberRationalPullback_morphEq CTop 2) eW
  rw [hhcp, hnat, hCneg', hneg1, hneg2, ← hhcp]

end HodgeAtoms
