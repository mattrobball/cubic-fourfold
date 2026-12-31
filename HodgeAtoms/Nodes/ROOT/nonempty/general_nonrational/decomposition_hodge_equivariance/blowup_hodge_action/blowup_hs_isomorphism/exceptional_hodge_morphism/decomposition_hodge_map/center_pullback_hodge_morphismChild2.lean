module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.center_pullback_hodge_morphismChild2PreservesFilteredImage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.center_pullback_hodge_morphismChild2PreservesDegree

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular
open HodgeAtoms.TwistInvariance
open scoped DirectSum TensorProduct

namespace HodgeAtoms

/-- In every nonnegative cohomological degree, the transported Betti pullback lifts to the
hypercohomology of each truncation of the holomorphic de Rham complex. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.center_pullback_hodge_morphism.child2"]
theorem centerPullbackFilteredDeRham
    {X Y : Over (Spec (CommRingCat.of ℂ))} (f : X ⟶ Y)
    [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [AlgebraicGeometry.IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (G : (⨁ k : ℕ, DeRhamHypercohomology Y (k : ℤ)) →ₗ[ℂ]
      (⨁ k : ℕ, DeRhamHypercohomology X (k : ℤ)))
    (hG : ∀ z : ℂ ⊗[ℚ] (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type)),
      totalBettiToDeRham X
          (((DirectSum.lmap (fun k : ℕ =>
            cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap f)))).baseChange ℂ) z) =
        G (totalBettiToDeRham Y z)) :
    ∀ (p : ℤ) (n : ℕ),
      ∃ P : FilteredDeRhamHypercohomology Y p (n : ℤ) →+
          FilteredDeRhamHypercohomology X p (n : ℤ),
        ∀ a : FilteredDeRhamHypercohomology Y p (n : ℤ),
          G (DirectSum.lof ℂ ℕ (fun k => DeRhamHypercohomology Y (k : ℤ)) n
              (filteredToDeRhamCohomology Y p (n : ℤ) a)) =
            DirectSum.lof ℂ ℕ (fun k => DeRhamHypercohomology X (k : ℤ)) n
              (filteredToDeRhamCohomology X p (n : ℤ) (P a)) := by
  intro p n
  have hPreservesFiltration :
      ∀ a : FilteredDeRhamHypercohomology Y p (n : ℤ),
        DirectSum.component ℂ ℕ (fun k => DeRhamHypercohomology X (k : ℤ)) n
          (G (DirectSum.lof ℂ ℕ (fun k => DeRhamHypercohomology Y (k : ℤ)) n
            (filteredToDeRhamCohomology Y p (n : ℤ) a))) ∈
          (filteredToDeRhamCohomology X p (n : ℤ)).range :=
    centerPullbackFilteredDeRham_preserves_filtered_image f G hG p n
  have hDegree :
      ∀ a : FilteredDeRhamHypercohomology Y p (n : ℤ),
        G (DirectSum.lof ℂ ℕ (fun k => DeRhamHypercohomology Y (k : ℤ)) n
            (filteredToDeRhamCohomology Y p (n : ℤ) a)) =
          DirectSum.lof ℂ ℕ (fun k => DeRhamHypercohomology X (k : ℤ)) n
            (DirectSum.component ℂ ℕ (fun k => DeRhamHypercohomology X (k : ℤ)) n
              (G (DirectSum.lof ℂ ℕ (fun k => DeRhamHypercohomology Y (k : ℤ)) n
                (filteredToDeRhamCohomology Y p (n : ℤ) a)))) :=
    fun a => centerPullbackFilteredDeRham_preserves_degree f G hG n
      (filteredToDeRhamCohomology Y p (n : ℤ) a)
  letI : SMul ℂ (FilteredDeRhamHypercohomology X p (n : ℤ)) :=
    ⟨fun c a => hypercohomologyMap X (hodgeFilteredDeRhamComplexScalar X p c) (n : ℤ) a⟩
  letI : SMul ℂ (FilteredDeRhamHypercohomology Y p (n : ℤ)) :=
    ⟨fun c a => hypercohomologyMap Y (hodgeFilteredDeRhamComplexScalar Y p c) (n : ℤ) a⟩
  have hScalarAddX (a b : ℂ) :
      hodgeFilteredDeRhamComplexScalar X p (a + b) =
        hodgeFilteredDeRhamComplexScalar X p a + hodgeFilteredDeRhamComplexScalar X p b := by
    unfold hodgeFilteredDeRhamComplexScalar
    rw [scalarHolomorphicDeRhamComplexInt_add]
    have hRest :
        HomologicalComplex.restrictionMap
            (scalarHolomorphicDeRhamComplexInt X a + scalarHolomorphicDeRhamComplexInt X b)
            (ComplexShape.embeddingUpIntGE p) =
          HomologicalComplex.restrictionMap (scalarHolomorphicDeRhamComplexInt X a)
              (ComplexShape.embeddingUpIntGE p) +
            HomologicalComplex.restrictionMap (scalarHolomorphicDeRhamComplexInt X b)
              (ComplexShape.embeddingUpIntGE p) := by
      apply HomologicalComplex.hom_ext
      intro i
      simp [HomologicalComplex.restrictionMap_f, HomologicalComplex.add_f_apply]
    change HomologicalComplex.extendMap
        (HomologicalComplex.restrictionMap
          (scalarHolomorphicDeRhamComplexInt X a + scalarHolomorphicDeRhamComplexInt X b)
          (ComplexShape.embeddingUpIntGE p))
        (ComplexShape.embeddingUpIntGE p) =
      HomologicalComplex.extendMap
          (HomologicalComplex.restrictionMap (scalarHolomorphicDeRhamComplexInt X a)
            (ComplexShape.embeddingUpIntGE p))
          (ComplexShape.embeddingUpIntGE p) +
        HomologicalComplex.extendMap
          (HomologicalComplex.restrictionMap (scalarHolomorphicDeRhamComplexInt X b)
            (ComplexShape.embeddingUpIntGE p))
          (ComplexShape.embeddingUpIntGE p)
    rw [hRest, HomologicalComplex.extendMap_add]
  have hScalarOneX : hodgeFilteredDeRhamComplexScalar X p 1 = 𝟙 _ := by
    unfold hodgeFilteredDeRhamComplexScalar
    rw [scalarHolomorphicDeRhamComplexInt_one, HomologicalComplex.stupidTruncMap_id]
    rfl
  have hScalarMulX (a b : ℂ) :
      hodgeFilteredDeRhamComplexScalar X p (a * b) =
        hodgeFilteredDeRhamComplexScalar X p b ≫ hodgeFilteredDeRhamComplexScalar X p a := by
    unfold hodgeFilteredDeRhamComplexScalar
    rw [scalarHolomorphicDeRhamComplexInt_mul, HomologicalComplex.stupidTruncMap_comp]
    rfl
  letI : Module ℂ (FilteredDeRhamHypercohomology X p (n : ℤ)) :=
    hypercohomologyModule X (hodgeFilteredDeRhamComplexScalar X p) (n : ℤ)
      (fun _ _ => rfl) hScalarAddX hScalarOneX hScalarMulX
  have hScalarAddY (a b : ℂ) :
      hodgeFilteredDeRhamComplexScalar Y p (a + b) =
        hodgeFilteredDeRhamComplexScalar Y p a + hodgeFilteredDeRhamComplexScalar Y p b := by
    unfold hodgeFilteredDeRhamComplexScalar
    rw [scalarHolomorphicDeRhamComplexInt_add]
    have hRest :
        HomologicalComplex.restrictionMap
            (scalarHolomorphicDeRhamComplexInt Y a + scalarHolomorphicDeRhamComplexInt Y b)
            (ComplexShape.embeddingUpIntGE p) =
          HomologicalComplex.restrictionMap (scalarHolomorphicDeRhamComplexInt Y a)
              (ComplexShape.embeddingUpIntGE p) +
            HomologicalComplex.restrictionMap (scalarHolomorphicDeRhamComplexInt Y b)
              (ComplexShape.embeddingUpIntGE p) := by
      apply HomologicalComplex.hom_ext
      intro i
      simp [HomologicalComplex.restrictionMap_f, HomologicalComplex.add_f_apply]
    change HomologicalComplex.extendMap
        (HomologicalComplex.restrictionMap
          (scalarHolomorphicDeRhamComplexInt Y a + scalarHolomorphicDeRhamComplexInt Y b)
          (ComplexShape.embeddingUpIntGE p))
        (ComplexShape.embeddingUpIntGE p) =
      HomologicalComplex.extendMap
          (HomologicalComplex.restrictionMap (scalarHolomorphicDeRhamComplexInt Y a)
            (ComplexShape.embeddingUpIntGE p))
          (ComplexShape.embeddingUpIntGE p) +
        HomologicalComplex.extendMap
          (HomologicalComplex.restrictionMap (scalarHolomorphicDeRhamComplexInt Y b)
            (ComplexShape.embeddingUpIntGE p))
          (ComplexShape.embeddingUpIntGE p)
    rw [hRest, HomologicalComplex.extendMap_add]
  have hScalarOneY : hodgeFilteredDeRhamComplexScalar Y p 1 = 𝟙 _ := by
    unfold hodgeFilteredDeRhamComplexScalar
    rw [scalarHolomorphicDeRhamComplexInt_one, HomologicalComplex.stupidTruncMap_id]
    rfl
  have hScalarMulY (a b : ℂ) :
      hodgeFilteredDeRhamComplexScalar Y p (a * b) =
        hodgeFilteredDeRhamComplexScalar Y p b ≫ hodgeFilteredDeRhamComplexScalar Y p a := by
    unfold hodgeFilteredDeRhamComplexScalar
    rw [scalarHolomorphicDeRhamComplexInt_mul, HomologicalComplex.stupidTruncMap_comp]
    rfl
  letI : Module ℂ (FilteredDeRhamHypercohomology Y p (n : ℤ)) :=
    hypercohomologyModule Y (hodgeFilteredDeRhamComplexScalar Y p) (n : ℤ)
      (fun _ _ => rfl) hScalarAddY hScalarOneY hScalarMulY
  have hCommX (c : ℂ) : hodgeFilteredDeRhamComplexScalar X p c ≫
      hodgeFilteredDeRhamInclusion X p =
        hodgeFilteredDeRhamInclusion X p ≫ scalarHolomorphicDeRhamComplexInt X c :=
    HomologicalComplex.stupidTruncMap_comp_stupidTruncInclusion
      (ComplexShape.embeddingUpIntGE p) (scalarHolomorphicDeRhamComplexInt X c)
  have hCommY (c : ℂ) : hodgeFilteredDeRhamComplexScalar Y p c ≫
      hodgeFilteredDeRhamInclusion Y p =
        hodgeFilteredDeRhamInclusion Y p ≫ scalarHolomorphicDeRhamComplexInt Y c :=
    HomologicalComplex.stupidTruncMap_comp_stupidTruncInclusion
      (ComplexShape.embeddingUpIntGE p) (scalarHolomorphicDeRhamComplexInt Y c)
  let fX : FilteredDeRhamHypercohomology X p (n : ℤ) →ₗ[ℂ]
      DeRhamHypercohomology X (n : ℤ) := {
    toFun := filteredToDeRhamCohomology X p (n : ℤ)
    map_add' := (filteredToDeRhamCohomology X p (n : ℤ)).map_add
    map_smul' := by
      intro c a
      change hypercohomologyMap X (hodgeFilteredDeRhamInclusion X p) (n : ℤ)
          (hypercohomologyMap X (hodgeFilteredDeRhamComplexScalar X p c) (n : ℤ) a) =
        hypercohomologyMap X (scalarHolomorphicDeRhamComplexInt X c) (n : ℤ)
          (hypercohomologyMap X (hodgeFilteredDeRhamInclusion X p) (n : ℤ) a)
      rw [← hypercohomologyMap_comp_apply, ← hypercohomologyMap_comp_apply]
      rw [hCommX c]
  }
  let fY : FilteredDeRhamHypercohomology Y p (n : ℤ) →ₗ[ℂ]
      DeRhamHypercohomology Y (n : ℤ) := {
    toFun := filteredToDeRhamCohomology Y p (n : ℤ)
    map_add' := (filteredToDeRhamCohomology Y p (n : ℤ)).map_add
    map_smul' := by
      intro c a
      change hypercohomologyMap Y (hodgeFilteredDeRhamInclusion Y p) (n : ℤ)
          (hypercohomologyMap Y (hodgeFilteredDeRhamComplexScalar Y p c) (n : ℤ) a) =
        hypercohomologyMap Y (scalarHolomorphicDeRhamComplexInt Y c) (n : ℤ)
          (hypercohomologyMap Y (hodgeFilteredDeRhamInclusion Y p) (n : ℤ) a)
      rw [← hypercohomologyMap_comp_apply, ← hypercohomologyMap_comp_apply]
      rw [hCommY c]
  }
  let pullbackComponent : FilteredDeRhamHypercohomology Y p (n : ℤ) →ₗ[ℂ]
      DeRhamHypercohomology X (n : ℤ) :=
    (DirectSum.component ℂ ℕ (fun k => DeRhamHypercohomology X (k : ℤ)) n).comp
      (G.comp ((DirectSum.lof ℂ ℕ (fun k => DeRhamHypercohomology Y (k : ℤ)) n).comp fY))
  have hLift :
      (∀ a : FilteredDeRhamHypercohomology Y p (n : ℤ),
        DirectSum.component ℂ ℕ (fun k => DeRhamHypercohomology X (k : ℤ)) n
          (G (DirectSum.lof ℂ ℕ (fun k => DeRhamHypercohomology Y (k : ℤ)) n
            (filteredToDeRhamCohomology Y p (n : ℤ) a))) ∈
          (filteredToDeRhamCohomology X p (n : ℤ)).range) →
      ∃ P : FilteredDeRhamHypercohomology Y p (n : ℤ) →+
          FilteredDeRhamHypercohomology X p (n : ℤ),
        ∀ a : FilteredDeRhamHypercohomology Y p (n : ℤ),
          G (DirectSum.lof ℂ ℕ (fun k => DeRhamHypercohomology Y (k : ℤ)) n
              (filteredToDeRhamCohomology Y p (n : ℤ) a)) =
            DirectSum.lof ℂ ℕ (fun k => DeRhamHypercohomology X (k : ℤ)) n
              (filteredToDeRhamCohomology X p (n : ℤ) (P a)) := by
    intro hP
    have hRange : ∀ a, pullbackComponent a ∈ fX.range := by
      intro a
      simpa [pullbackComponent, fX, fY] using hP a
    let liftToRange : FilteredDeRhamHypercohomology Y p (n : ℤ) →ₗ[ℂ] fX.range :=
      LinearMap.codRestrict fX.range pullbackComponent hRange
    have hSurj : fX.rangeRestrict.range = ⊤ :=
      LinearMap.range_eq_top_of_surjective _ (LinearMap.surjective_rangeRestrict fX)
    obtain ⟨s, hsection⟩ :=
      LinearMap.exists_rightInverse_of_surjective fX.rangeRestrict hSurj
    let P : FilteredDeRhamHypercohomology Y p (n : ℤ) →ₗ[ℂ]
        FilteredDeRhamHypercohomology X p (n : ℤ) := s.comp liftToRange
    refine ⟨P.toAddMonoidHom, ?_⟩
    intro a
    have hSectionAt :=
      congrArg (fun T : fX.range →ₗ[ℂ] fX.range => T (liftToRange a)) hsection
    have hValue := congrArg (fun z : fX.range =>
      (z : DeRhamHypercohomology X (n : ℤ))) hSectionAt
    have hLifted : fX (P a) = pullbackComponent a := by
      simpa [P, liftToRange, LinearMap.comp_apply, LinearMap.rangeRestrict,
        LinearMap.codRestrict_apply] using hValue
    rw [hDegree a]
    congr 1
    simpa [pullbackComponent, fX, fY] using hLifted.symm
  exact hLift hPreservesFiltration

end HodgeAtoms
