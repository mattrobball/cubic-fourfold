module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.fiber_embedding
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.intersection_function
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class

import HodgeAtoms.Nodes.ROOT.cubic_nonrational_of_ambient.cycle_fiber_iso
import HodgeAtoms.Nodes.ROOT.cubic_nonrational_of_ambient.point_form
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.intersection_function.api
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.intersection_function.iso
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.hypersurface_hodge_span
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.hypersurface_primitive_positive
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_iso_singular_cohomology_equiv.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api.rational_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration.api.rationalIntegration_degreeComponent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.tangent_class.power_one
import HodgeAtoms.Nodes.ROOT.cubic_nonrational_of_ambient.cycle_pow_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_cohomology.fourth_cup_power
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.zero_class_powers.complex_top_integral.rational_hyperplane_power
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.api.singularCohomologyCupPower_succ
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.fiber_pairing_data_public.cubicFiberGeometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_section_indep_public.single_mem_cyclesOfDimension
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry.Chow

namespace HodgeAtoms


/-- Identify the actual fiber with the smooth hypersurface of a form representing its parameter
point. The identification commutes with the inclusions into projective five-space. -/
private theorem cubicFiber_exists_polynomial_model
    (b : ComplexPoint (Over.mk
      («def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom))) :
    ∃ (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
      (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
      (_ : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2),
      let Y := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
      ∃ (e : cubicFiberX b ≅ Y) (iY : Y ⟶ (standardProjectiveO1 5).1),
        iY.left = cubicHypersurfaceInclusion F hF hhom ∧
        e.hom.left ≫ iY.left = (cubicFiberEmbedding b).left := by
  obtain ⟨F, hF, hhom, hb⟩ := exists_cubicFormPoint_of_parameterPoint b
  obtain ⟨_, _, _, _, _, _, hSmoothIff, _⟩ :=
    «def.cubic_fourfold.fiber_identification» F hF hhom
  have hsmooth := (hSmoothIff _ hb).2 ⟨b.left, rfl⟩
  obtain ⟨e, i, hi, hcompat, _, _, _, _, _, _, _, _⟩ :=
    cubicCycleFiberIso F hF hhom hsmooth b hb
  let Y := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
  let iY : Y ⟶ (standardProjectiveO1 5).1 :=
    Over.homMk (cubicHypersurfaceInclusion F hF hhom) (by
      obtain ⟨a, ha⟩ := cubicAmbientProjectiveSpaceComparison
      have hfactor := cubicHypersurfaceStructureMapFactorization F hF hhom a ha
      rw [ha] at hfactor
      letI : GradedRing (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) :=
        MvPolynomial.gradedAlgebra
      rw [show (standardProjectiveO1 5).1.hom =
        Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) ≫
          Spec.map (CommRingCat.ofHom
            (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 0))) from by
        change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) = _
        rw [Proj.toSpecCoeff_def]]
      exact hfactor)
  exact ⟨F, hF, hhom, hsmooth, e, iY, rfl,
    hcompat.trans hi⟩

open AlgebraicTopology.Singular MonoidalCategory in
/-- The cup square of the canonical hyperplane class of a smooth cubic fiber has
self-intersection three. -/
theorem cubicFiberHyperplaneSquare_norm_three
    (b : ComplexPoint (Over.mk
      («def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom))) :
    let X := cubicFiberX b
    let geometry := cubicFiberGeometry b
    letI : IsClosedImmersion (cubicFiberEmbedding b).left :=
      (cubicFiberEmbedding_left b).symm ▸ geometry.2.1
    letI : AlgebraicGeometry.IsIntegral X.left := geometry.2.2.1
    letI : IsProjective X.hom := geometry.2.2.2.2.1
    letI : Smooth X.hom := geometry.2.2.2.2.2.2.1
    letI : SmoothOfRelativeDimension 4 X.hom := geometry.2.2.2.2.2.2.2
    let T := TopCat.of (ComplexPoint X)
    let h := hyperplaneClass X (cubicFiberEmbedding b)
    let hs := (singularCohomologyCupPower T h).1 2
    fourfoldIntersection X hs hs = 3 := by
  intro X geometry T h hs
  let : IsClosedImmersion (cubicFiberEmbedding b).left :=
    (cubicFiberEmbedding_left b).symm ▸ geometry.2.1
  let : AlgebraicGeometry.IsIntegral X.left := geometry.2.2.1
  let : IsProjective X.hom := geometry.2.2.2.2.1
  let : Smooth X.hom := geometry.2.2.2.2.2.2.1
  let : SmoothOfRelativeDimension 4 X.hom := geometry.2.2.2.2.2.2.2
  obtain ⟨F, hF, hhom, hb⟩ := exists_cubicFormPoint_of_parameterPoint b
  obtain ⟨_, _, _, _, _, _, hSmoothIff, _⟩ :=
    «def.cubic_fourfold.fiber_identification» F hF hhom
  have hsmooth := (hSmoothIff _ hb).2 ⟨b.left, rfl⟩
  obtain ⟨e, i, hi, hcompat, _, _, _, _, _, _, _, _⟩ :=
    cubicCycleFiberIso F hF hhom hsmooth b hb
  let Y := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
  let : Smooth Y.hom := hsmooth
  let : IsProjective Y.hom := cubicHypersurface_isProjective F hF hhom hsmooth
  let : AlgebraicGeometry.IsIntegral Y.left := (cubicHypersurface_isIntegral F hF hhom hsmooth).1
  let : SmoothOfRelativeDimension 4 Y.hom :=
    cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
  let iY : Y ⟶ (standardProjectiveO1 5).1 :=
    Over.homMk (cubicHypersurfaceInclusion F hF hhom) (by
      obtain ⟨a, ha⟩ := cubicAmbientProjectiveSpaceComparison
      have hfactor := cubicHypersurfaceStructureMapFactorization F hF hhom a ha
      rw [ha] at hfactor
      letI : GradedRing (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) :=
        MvPolynomial.gradedAlgebra
      rw [show (standardProjectiveO1 5).1.hom =
        Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) ≫
          Spec.map (CommRingCat.ofHom
            (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 0))) from by
        change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) = _
        rw [Proj.toSpecCoeff_def]]
      exact hfactor)
  let : IsClosedImmersion iY.left := cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
  have hOver : e.hom.left ≫ iY.left = (cubicFiberEmbedding b).left :=
    hcompat.trans hi
  let S := TopCat.of (ComplexPoint Y)
  let q := (singularCohomologyCupPower S (hyperplaneClass Y iY)).1 4
  have hFourth : fourfoldIsoSingularCohomologyEquiv X Y 8 e q =
      (singularCohomologyCupPower T h).1 4 :=
    cubicCyclePowPullback e.hom (cubicFiberEmbedding b) iY hOver 4
  have hSquare : hs = T.singularCup ℚ (λ_ _).inv (λ_ _).hom 2 2 4 rfl h h := by
    rw [show hs = (singularCohomologyCupPower T h).1 2 from rfl,
      singularCohomologyCupPower_succ T h 1, tangentClass_power_one T h]
  have hCupFourth : T.singularCup ℚ (λ_ _).inv (λ_ _).hom 4 4 8 rfl hs hs =
      (singularCohomologyCupPower T h).1 4 := by
    rw [hSquare]
    exact (singularCohomologyCupPower_four T h).symm
  rw [fourfoldIntersection_apply]
  change rationalIntegration 4 X
    (DirectSum.of (β := fun k => Cohomology ℚ T k) 8
      ((cochainModelComparison ℚ T 8).inv
        (T.singularCup ℚ (λ_ _).inv (λ_ _).hom 4 4 8 rfl hs hs))) = 3
  rw [hCupFourth, ← hFourth]
  have hTransport :
      rationalIntegration 4 X (DirectSum.of (β := fun k => Cohomology ℚ T k) 8
        ((cochainModelComparison ℚ T 8).inv (fourfoldIsoSingularCohomologyEquiv X Y 8 e q))) =
      rationalIntegration 4 Y (DirectSum.of (β := fun k => Cohomology ℚ S k) 8
        ((cochainModelComparison ℚ S 8).inv q)) := by
    let f : T ⟶ S := complexAnalytification.map e.hom
    have hMap : fourfoldIsoSingularCohomologyEquiv X Y 8 e q =
        TopCat.singularCohomologyMap f 8 q :=
      fourfoldIsoSingularCohomologyEquiv_apply X Y 8 e q
    have hCancel (U : TopCat.{0})
        (a : U.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 8) :
        (cochainModelComparison ℚ U 8).hom ((cochainModelComparison ℚ U 8).inv a) = a :=
      ConcreteCategory.congr_hom (cochainModelComparison ℚ U 8).inv_hom_id a
    have hPull :
        (cochainModelComparison ℚ T 8).inv (fourfoldIsoSingularCohomologyEquiv X Y 8 e q) =
        cohomologyMap ℚ 8 f ((cochainModelComparison ℚ S 8).inv q) := by
      apply (cochainModelComparison ℚ T 8).toLinearEquiv.injective
      change (cochainModelComparison ℚ T 8).hom
          ((cochainModelComparison ℚ T 8).inv (fourfoldIsoSingularCohomologyEquiv X Y 8 e q)) =
        (cochainModelComparison ℚ T 8).hom
          (cohomologyMap ℚ 8 f ((cochainModelComparison ℚ S 8).inv q))
      rw [hCancel, rationalCochainModelComparison_naturality, hCancel, hMap]
    have hFund : homologyMap ℚ 8 f (rationalFundamentalClass 4 X) =
        rationalFundamentalClass 4 Y :=
      rationalFundamentalClass_map_iso 4 X Y e
    rw [hPull, rationalIntegration_degreeComponent, rationalIntegration_degreeComponent,
      cohomologyEquivDualHomology_cohomologyMap, hFund]
  exact hTransport.trans (cubicHyperplanePowerFourRationalIntegral F hF hhom hsmooth)

/-- Primitive positivity transported from the polynomial cubic to an isomorphic
fourfold, for the span of the pulled-back hyperplane square and a surface class. -/
private theorem fourfoldIntersection_positive_of_cubicIso
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2)
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left] [IsLocallyNoetherian X.left]
    [IsProjective X.hom] [Smooth X.hom] [SmoothOfRelativeDimension 4 X.hom]
    (a : TensorProduct ℤ ℚ (ChowGroup X.left 2)) :
    letI : X.left.Over (Spec (CommRingCat.of ℂ)) := ⟨X.hom⟩
    letI : LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType X.hom)
    let Y := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    letI : Smooth Y.hom := hsmooth
    let T := TopCat.of (ComplexPoint X)
    let V := T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 4
    ∀ (e : X ≅ Y) (i : Y ⟶ (standardProjectiveO1 5).1) [IsClosedImmersion i.left],
      i.left = cubicHypersurfaceInclusion F hF hhom →
      let E := fourfoldIsoSingularCohomologyEquiv X Y 4 e
      let hs := E ((singularCohomologyCupPower (TopCat.of (ComplexPoint Y))
        (hyperplaneClass Y i)).1 2)
      let z := projectiveCohomologicalClass X 4 2 a
      ∀ (hsX zX : V), hsX = hs → zX = z →
        ∀ v ∈ Submodule.span ℚ ({hsX, zX} : Set V),
          fourfoldIntersection X v hsX = 0 → v ≠ 0 → 0 < fourfoldIntersection X v v := by
  intro Y T V e i hClosed hi E hs z hsX zX hhs hz
  subst hsX
  subst zX
  intro v hv hOrthogonal hvNonzero
  let : IsClosedImmersion i.left := hClosed
  let : Smooth Y.hom := hsmooth
  let : IsProjective Y.hom := cubicHypersurface_isProjective F hF hhom hsmooth
  let : AlgebraicGeometry.IsIntegral Y.left := (cubicHypersurface_isIntegral F hF hhom hsmooth).1
  let : SmoothOfRelativeDimension 4 Y.hom :=
    cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
  let hsY := (singularCohomologyCupPower (TopCat.of (ComplexPoint Y)) (hyperplaneClass Y i)).1 2
  let zY := E.symm z
  let vY := E.symm v
  have hvPull : E vY = v := E.apply_symm_apply v
  have hvSpan : vY ∈ Submodule.span ℚ ({hsY, zY} : Set _) := by
    have hsTransport : E.symm hs = hsY := E.symm_apply_apply hsY
    have hImage := Set.image_pair E.symm.toLinearMap hs z
    change E.symm.toLinearMap '' {hs, z} = {E.symm hs, zY} at hImage
    rw [hsTransport] at hImage
    rw [← hImage, ← Submodule.map_span]
    exact Submodule.mem_map.mpr ⟨v, hv, rfl⟩
  let : IsLocallyNoetherian Y.left := (isNoetherian_of_isProjective Y).toIsLocallyNoetherian
  have hvHodge := cubicHypersurface_surfaceSpanHodge X Y e i a vY hvSpan
  have hvOrthogonal : fourfoldIntersection Y vY hsY = 0 := by
    rw [← fourfoldIntersection_iso X Y e vY hsY]
    change fourfoldIntersection X (E vY) hs = 0
    rw [hvPull]
    exact hOrthogonal
  have hvYNonzero : vY ≠ 0 := by
    intro heq
    apply hvNonzero
    rw [← hvPull, heq, map_zero]
  have hvPositive := cubicHypersurface_rationalPrimitivePositive F hF hhom hsmooth
    i hi vY hvHodge hvOrthogonal hvYNonzero
  have hSelf := fourfoldIntersection_iso X Y e vY vY
  change fourfoldIntersection X (E vY) (E vY) = fourfoldIntersection Y vY vY at hSelf
  rw [hvPull] at hSelf
  rwa [hSelf]

open scoped Classical in
/-- Primitive positivity on the span of the canonical hyperplane square and the
Betti Poincaré dual of the given integral surface on the actual smooth cubic fiber. -/
private theorem cubicFiberIntersection_positive_of_chow
    (b : ComplexPoint (Over.mk
      («def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom)))
    (D : pointsOfDimension (pullback «def.parameter_space_of_cubics».2.2.2 b.left) 2) :
    let X := cubicFiberX b
    letI : X.left.Over (Spec (CommRingCat.of ℂ)) := ⟨X.hom⟩
    let geometry := cubicFiberGeometry b
    letI : IsClosedImmersion (cubicFiberEmbedding b).left :=
      (cubicFiberEmbedding_left b).symm ▸ geometry.2.1
    letI : AlgebraicGeometry.IsIntegral X.left := geometry.2.2.1
    letI : IsLocallyNoetherian X.left := geometry.2.2.2.1
    letI : IsProjective X.hom := geometry.2.2.2.2.1
    letI : LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ)) := geometry.2.2.2.2.2.1
    letI : Smooth X.hom := geometry.2.2.2.2.2.2.1
    letI : SmoothOfRelativeDimension 4 X.hom := geometry.2.2.2.2.2.2.2
    let T := TopCat.of (ComplexPoint X)
    let h := hyperplaneClass X (cubicFiberEmbedding b)
    let hs0 := (singularCohomologyCupPower T h).1 2
    let z0 := projectiveCohomologicalClass X 4 2
      ((1 : ℚ) ⊗ₜ[ℤ] cycleClass
        (⟨Function.locallyFinsuppWithin.single D.1 1,
          Chow.single_mem_cyclesOfDimension D.2⟩ : cyclesOfDimension X.left 2))
    let I := fourfoldIntersection X
    let V := T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 4
    ∀ v ∈ Submodule.span ℚ ({hs0, z0} : Set V),
      I v hs0 = 0 → v ≠ 0 → 0 < I v v := by
  intro X geometry T h hs0 z0 I V v hv hOrthogonal hvNonzero
  let : X.left.Over (Spec (CommRingCat.of ℂ)) := ⟨X.hom⟩
  let : IsClosedImmersion (cubicFiberEmbedding b).left :=
    (cubicFiberEmbedding_left b).symm ▸ geometry.2.1
  let : AlgebraicGeometry.IsIntegral X.left := geometry.2.2.1
  let : IsLocallyNoetherian X.left := geometry.2.2.2.1
  let : IsProjective X.hom := geometry.2.2.2.2.1
  let : LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ)) := geometry.2.2.2.2.2.1
  let : Smooth X.hom := geometry.2.2.2.2.2.2.1
  let : SmoothOfRelativeDimension 4 X.hom := geometry.2.2.2.2.2.2.2
  obtain ⟨a, hz⟩ : ∃ a : TensorProduct ℤ ℚ (ChowGroup X.left 2),
      z0 = projectiveCohomologicalClass X 4 2 a := by
    with_reducible exact ⟨_, rfl⟩
  obtain ⟨F, hF, hhom, hsmooth, e, iY, hiY, hOver⟩ := cubicFiber_exists_polynomial_model b
  let Y := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
  let : Smooth Y.hom := hsmooth
  let : IsClosedImmersion iY.left :=
    hiY.symm ▸ cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
  let E := fourfoldIsoSingularCohomologyEquiv X Y 4 e
  let hsY := (singularCohomologyCupPower (TopCat.of (ComplexPoint Y)) (hyperplaneClass Y iY)).1 2
  have hSquare : E hsY = hs0 :=
    cubicCyclePowPullback e.hom (cubicFiberEmbedding b) iY hOver 2
  exact fourfoldIntersection_positive_of_cubicIso F hF hhom hsmooth X a e iY hiY
    hs0 z0 hSquare.symm hz v hv hOrthogonal hvNonzero

open scoped Classical in
/-- Package a symmetric intersection function with the proposed norm and primitive
positivity, taking the subspace generated by the two designated classes. -/
private theorem pairingData_of_intersection
    {V : Type} [AddCommGroup V] [Module ℚ V] (I : V → V → ℚ) (hs0 z0 : V)
    (hBilinear : ∃ pair : V →ₗ[ℚ] V →ₗ[ℚ] ℚ,
      (∀ v w, pair v w = I v w) ∧ (∀ v w, pair v w = pair w v))
    (hNorm : I hs0 hs0 = 3)
    (hPos : ∀ v ∈ Submodule.span ℚ ({hs0, z0} : Set V),
      I v hs0 = 0 → v ≠ 0 → 0 < I v v) :
    ∃ (pair : V →ₗ[ℚ] V →ₗ[ℚ] ℚ) (Q : Submodule ℚ V) (hs z : V),
      hs = hs0 ∧ z = z0 ∧
      (∀ v w, pair v w = I v w) ∧
      (∀ v w, pair v w = pair w v) ∧
      (pair hs hs = 3) ∧
      (∀ v ∈ Q, pair v hs = 0 → v ≠ 0 → 0 < pair v v) ∧
      (hs ∈ Q ∧ z ∈ Q) := by
  obtain ⟨pair, hPair, hSymm⟩ := hBilinear
  refine ⟨pair, Submodule.span ℚ {hs0, z0}, hs0, z0, rfl, rfl, hPair, hSymm, ?_, ?_,
    Submodule.subset_span (by simp), Submodule.subset_span (by simp)⟩
  · rwa [hPair]
  · intro v hv hOrthogonal hvNonzero
    rw [hPair] at hOrthogonal ⊢
    exact hPos v hv hOrthogonal hvNonzero

open scoped Classical in
/-- Single-fiber intersection data on a smooth cubic fiber: there is a bilinear pairing on
`H⁴` extending the intersection function, with the stated symmetry, norm and positivity. -/
@[blueprint "cubic_fiber_pairing_data"]
theorem cubicFiberPairingData
    (b : ComplexPoint (Over.mk
      («def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom)))
    (D : pointsOfDimension (pullback «def.parameter_space_of_cubics».2.2.2 b.left) 2) :
    let X := cubicFiberX b
    letI : X.left.Over (Spec (CommRingCat.of ℂ)) := ⟨X.hom⟩
    let geometry := cubicFiberGeometry b
    letI : IsClosedImmersion (cubicFiberEmbedding b).left :=
      (cubicFiberEmbedding_left b).symm ▸ geometry.2.1
    letI : AlgebraicGeometry.IsIntegral X.left := geometry.2.2.1
    letI : IsLocallyNoetherian X.left := geometry.2.2.2.1
    letI : IsProjective X.hom := geometry.2.2.2.2.1
    letI : LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ)) := geometry.2.2.2.2.2.1
    letI : Smooth X.hom := geometry.2.2.2.2.2.2.1
    letI : SmoothOfRelativeDimension 4 X.hom := geometry.2.2.2.2.2.2.2
    let T := TopCat.of (ComplexPoint X)
    let h := hyperplaneClass X (cubicFiberEmbedding b)
    let hs0 := (singularCohomologyCupPower T h).1 2
    let z0 := projectiveCohomologicalClass X 4 2
      ((1 : ℚ) ⊗ₜ[ℤ] cycleClass
        (⟨Function.locallyFinsuppWithin.single D.1 1,
          Chow.single_mem_cyclesOfDimension D.2⟩ : cyclesOfDimension X.left 2))
    let I := fourfoldIntersection X
    ∃ (pair : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 4 →ₗ[ℚ]
        T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 4 →ₗ[ℚ] ℚ)
      (Q : Submodule ℚ (T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 4))
      (hs z : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 4),
      hs = hs0 ∧ z = z0 ∧
      (∀ v w, pair v w = I v w) ∧
      (∀ v w, pair v w = pair w v) ∧
      (pair hs hs = 3) ∧
      (∀ v ∈ Q, pair v hs = 0 → v ≠ 0 → 0 < pair v v) ∧
      (hs ∈ Q ∧ z ∈ Q) := by
  intro X geometry T h hs0 z0 I
  let : AlgebraicGeometry.IsIntegral X.left := geometry.2.2.1
  let : IsProjective X.hom := geometry.2.2.2.2.1
  let : Smooth X.hom := geometry.2.2.2.2.2.2.1
  let : SmoothOfRelativeDimension 4 X.hom := geometry.2.2.2.2.2.2.2
  let V := T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 4
  refine @pairingData_of_intersection V _ _ I hs0 z0 ?_ ?_ ?_
  · exact fourfoldIntersection_bilinear X
  · exact cubicFiberHyperplaneSquare_norm_three b
  · with_reducible exact cubicFiberIntersection_positive_of_chow b D

end HodgeAtoms
