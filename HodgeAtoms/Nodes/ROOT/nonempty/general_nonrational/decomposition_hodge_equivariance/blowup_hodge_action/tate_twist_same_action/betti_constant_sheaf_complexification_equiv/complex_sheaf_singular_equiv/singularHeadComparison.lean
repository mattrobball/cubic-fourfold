module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.Hodge.Filtration
public import HodgeConjecture.Definitions.AlgebraicGeometry.Cohomology.GlobalSections
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cohomology.SingularSheafComparison
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.SubdivisionCochain
public import Other.AlgebraicGeometry.Cohomology.GlobalSections
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveParacompact
public import Other.AlgebraicGeometry.Cohomology.SupportHypercohomology

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace

namespace HodgeAtoms.TwistInvariance

local instance sheafForgetAdditiveHead {T : Type} [TopologicalSpace T] :
    (TopCat.Sheaf.forget AddCommGrpCat.{0} (TopCat.of T)).Additive :=
  TopCat.Sheaf.instAdditivePresheafForget

local instance globalSectionsHeadAdditive {T : Type} [TopologicalSpace T] :
    (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor
      (TopCat.of T)).Additive :=
  (fun (Y : TopCat.{0}) => (inferInstance :
    (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y).Additive))
    (TopCat.of T)

/-- Head of the comparison for a coefficient field `R`: constant-sheaf cohomology
to HodgeConjecture singular cohomology, before the cochain-model and ULift
identifications. The scheme stays over `Spec ℂ` (its complex points are the
topological space), while the coefficients `R` are general. -/
@[blueprint "HodgeAtoms.TwistInvariance.singularHeadComparison", expose]
noncomputable def singularHeadComparison (R : Type) [Field R]
    (X : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (n : ℕ) :
    H^n(X; R) ≃+ AlgebraicTopology.Singular.Cohomology R (TopCat.of (ComplexPoint X)) n := by
  let T : TopCat.{0} := TopCat.of (ComplexPoint X)
  let S := singularCochainSheafComplexInt X R
  letI : HasDerivedCategory (AnalyticAdditiveSheaf X) :=
    HasDerivedCategory.standard (AnalyticAdditiveSheaf X)
  letI : T2Space (ComplexPoint X) := IsProjective.complexPoint_t2Space
  letI : ∀ U : TopologicalSpace.Opens (ComplexPoint X), ParacompactSpace U :=
    ComplexPoint.openParacompactSpace X
  let eAug : Hypercohomology X (constantFieldSheafComplexInt R X) (n : ℤ) ≃+
      Hypercohomology X S (n : ℤ) :=
    { toEquiv := Localization.SmallShiftedHom.postcompEquiv
        (constantsToSingularCochainComplexInt X R)
        (constantsToSingularCochainComplexInt_quasiIso X R)
      map_add' α β :=
        (hypercohomologyMap X (constantsToSingularCochainComplexInt X R) (n : ℤ)).map_add α β }
  let eHypGlobal : Hypercohomology X S (n : ℤ) ≃+
      (TopCat.Sheaf.globalSectionsComplexInt T S).homology (n : ℤ) := by
    letI : S.IsStrictlyGE 0 := by
      dsimp [S, singularCochainSheafComplexInt]
      infer_instance
    let hSflasque : ∀ q, TopCat.Sheaf.IsFlasque (S.X q) := by
      intro q
      by_cases hq : ∃ m : ℕ, (m : ℤ) = q
      · obtain ⟨m, rfl⟩ := hq
        let e := (AlgebraicTopology.Singular.singularCochainSheafComplex R T).extendXIso
          ComplexShape.embeddingUpNat (i := m) rfl
        let hP : TopCat.Presheaf.IsFlasque
            ((AlgebraicTopology.Singular.singularCochainSheafComplex R T).X m).obj := by
          change TopCat.Sheaf.IsFlasque
            (AlgebraicTopology.Singular.singularCochainSheaf R T m)
          infer_instance
        change TopCat.Presheaf.IsFlasque (S.X (m : ℤ)).obj
        exact @AlgebraicTopology.Singular.presheaf_isFlasque_of_iso _ _ _
          ((TopCat.Sheaf.forget AddCommGrpCat T).mapIso e.symm) hP
      · apply TopCat.Sheaf.IsFlasque.of_isZero
        exact (AlgebraicTopology.Singular.singularCochainSheafComplex R T).isZero_extend_X
          ComplexShape.embeddingUpNat q (fun i hi ↦ hq ⟨i, hi⟩)
    exact AlgebraicGeometry.ComplexPoint.hypercohomologyAddEquivGlobalSections X S 0 hSflasque
      (n : ℤ)
  let K := AlgebraicTopology.Singular.globalSingularCochainSheafComplex R T
  let eSectionsExtend : TopCat.Sheaf.globalSectionsComplexInt T S ≅
      K.extend ComplexShape.embeddingUpNat := by
    let F := TopCat.Sheaf.forget AddCommGrpCat T
    let E := (evaluation (Opens T)ᵒᵖ AddCommGrpCat).obj (.op ⊤)
    let G := TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor T
    letI : F.Additive := by dsimp [F]; infer_instance
    letI : E.Additive := by dsimp [E]; infer_instance
    let eComp : F ⋙ E ≅ G := Iso.refl _
    exact HomologicalComplex.mapExtendCanonicalIso G
        (AlgebraicTopology.Singular.singularCochainSheafComplex R T)
        ComplexShape.embeddingUpNat ≪≫
      (ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat).mapIso
        ((Functor.mapHomologicalComplexCompIso eComp (ComplexShape.up ℕ)).app
          (AlgebraicTopology.Singular.singularCochainSheafComplex R T)).symm
  letI : QuasiIso (AlgebraicTopology.Singular.topOpenToGlobalSingularCochainSheafComplex R T) :=
    AlgebraicTopology.Singular.topOpenToGlobalSingularCochainSheafComplex_quasiIso_univ R T
  let eRawToSheaf :=
    (asIso (HomologicalComplex.homologyMap
      (AlgebraicTopology.Singular.topOpenToGlobalSingularCochainSheafComplex R T) n))
        |>.addCommGroupIsoToAddEquiv
  let eRaw := AlgebraicTopology.Singular.ordinarySingularCohomologyEquivGlobalRaw R T n
  let eSheafToSingular : Hypercohomology X S (n : ℤ) ≃+
      AlgebraicTopology.Singular.Cohomology R T n :=
    eHypGlobal.trans <|
      (HomologicalComplex.homologyMapIso eSectionsExtend (n : ℤ)).addCommGroupIsoToAddEquiv
        |>.trans <| (K.extendHomologyIso ComplexShape.embeddingUpNat rfl)
          |>.addCommGroupIsoToAddEquiv.trans (eRawToSheaf.symm.trans eRaw.symm)
  exact (hypercohomologyAddEquivConstantCohomology R X n).symm.trans
    (eAug.trans eSheafToSingular)


end HodgeAtoms.TwistInvariance

end
