module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.Cohomology.SupportHypercohomology
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.SubdivisionCochain
public import HodgeConjecture.Lemmas.AlgebraicTopology.Sheaf.FlasqueExtendNat
public import Other.AlgebraicGeometry.Cohomology.GlobalSections

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular TopologicalSpace

namespace HodgeAtoms.TwistInvariance

/-- For `X` smooth and integral over `Spec ℂ` whose complex-point space `T` is Hausdorff
with every open subset paracompact, the rational comparison followed by the
ordinary-to-raw comparison and top-open sheafification equals, in degree-`n` homology of
`globalSingularCochainSheafComplex ℚ T`, the rational augmentation comparison followed by
the chosen hypercohomology-to-global-sections comparison, the canonical extension-by-zero
identification and the degree-`n` extension-by-zero homology identification. -/
@[blueprint "betti_constant_sheaf_complexification_equiv.coefficient_map_compatibility.constant_sheaf_to_raw.rational_global_sections"]
theorem rationalCohomologyAddEquivSingularCohomology_globalSections
    (X : Over (Spec (CommRingCat.of ℂ)))
    [IsIntegral X.left] [Smooth X.hom]
    [T2Space (ComplexPoint X)] [∀ U : Opens (ComplexPoint X), ParacompactSpace U]
    (n : ℕ) (x : H^n(X; ℚ)) :
    let T : TopCat.{0} := TopCat.of (ComplexPoint X)
    let G := TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor T
    letI : G.Additive :=
      (fun (Y : TopCat.{0}) => (inferInstance :
        (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y).Additive)) T
    let S := singularCochainSheafComplex ℚ T
    let K := globalSingularCochainSheafComplex ℚ T
    HomologicalComplex.homologyMap (topOpenToGlobalSingularCochainSheafComplex ℚ T) n
        (ordinarySingularCohomologyEquivGlobalRaw ℚ T n
          (rationalCohomologyAddEquivSingularCohomology X n x)) =
      (K.extendHomologyIso ComplexShape.embeddingUpNat (j := n) rfl).hom
        (HomologicalComplex.homologyMap
          (HomologicalComplex.mapExtendCanonicalIso G S ComplexShape.embeddingUpNat).hom
          (n : ℤ)
          (rationalSingularCochainHypercohomologyAddEquivGlobalSections X (n : ℤ)
            (rationalCohomologySingularCochainAddEquiv X n x))) := by
  let T : TopCat.{0} := TopCat.of (ComplexPoint X)
  let G := TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor T
  haveI : G.Additive :=
    (fun (Y : TopCat.{0}) => (inferInstance :
      (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y).Additive)) T
  let F := TopCat.Sheaf.forget AddCommGrpCat T
  let E := (evaluation (Opens T)ᵒᵖ AddCommGrpCat).obj (Opposite.op ⊤)
  haveI : (TopCat.Sheaf.forget AddCommGrpCat T).Additive := TopCat.Sheaf.instAdditivePresheafForget
  haveI : ((evaluation (Opens T)ᵒᵖ AddCommGrpCat).obj (Opposite.op ⊤)).Additive := by infer_instance
  let S := singularCochainSheafComplex ℚ T
  let canonX := HomologicalComplex.mapExtendCanonicalIso G S ComplexShape.embeddingUpNat
  let mX := (ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat).mapIso
    (((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ E)) (ComplexShape.up ℕ)).app S).symm)
  have keym : ((ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat).mapIso
    (((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ E)) (ComplexShape.up ℕ)).app S).symm)).hom = 𝟙 _ := by
    simp [Functor.mapHomologicalComplexCompIso, NatIso.mapHomologicalComplex,
      NatTrans.mapHomologicalComplex]
    exact HomologicalComplex.extendMap_id _ _
  unfold rationalCohomologyAddEquivSingularCohomology
    rationalSingularCochainHypercohomologyAddEquivCohomology
    AlgebraicTopology.Singular.HereditarilyParacompact.ordinaryRationalSingularCohomologyEquivGlobalSections
  simp
  have vh : HomologicalComplex.homologyMap (canonX.hom ≫ mX.hom) (↑n) =
      HomologicalComplex.homologyMap canonX.hom (↑n) := by
    refine Eq.trans (HomologicalComplex.homologyMap_comp _ _ _) ?_
    refine Eq.trans (congrArg (fun z => HomologicalComplex.homologyMap canonX.hom (↑n) ≫ z) ?_)
      (Category.comp_id _)
    exact (congrArg (HomologicalComplex.homologyMap · (↑n)) keym).trans
      (HomologicalComplex.homologyMap_id _ _)
  conv_lhs => rw [show (globalSectionsSingularCochainComplexIntIsoExtend X).hom = canonX.hom ≫ mX.hom from rfl]
  exact congrArg (fun φ => AddCommGrpCat.Hom.hom
    ((globalSingularCochainSheafComplex ℚ T).extendHomologyIso ComplexShape.embeddingUpNat
      (j := n) rfl).hom
    (AddCommGrpCat.Hom.hom φ (rationalSingularCochainHypercohomologyAddEquivGlobalSections X (n : ℤ)
      (rationalCohomologySingularCochainAddEquiv X n x)))) vh

end HodgeAtoms.TwistInvariance

end
