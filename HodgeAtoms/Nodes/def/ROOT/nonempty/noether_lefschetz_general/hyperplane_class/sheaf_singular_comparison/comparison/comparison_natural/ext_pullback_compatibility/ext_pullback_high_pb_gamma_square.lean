module
public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.Cohomology.GlobalSections
public import Other.Algebra.Homology.HomComplexPostcompNaturality
public import HodgeConjecture.Mathlib.Algebra.Homology.HomComplexPrecomp
public import HodgeConjecture.Mathlib.Algebra.Homology.Notation
public import Other.AlgebraicGeometry.Cohomology.HypercohomologyNaturality
public section
open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicTopology.Singular
open scoped Manifold ContDiff
namespace HodgeAtoms.SheafSingular

/-- Precomposition by a chain map out of the integer constant single complex
commutes with postcomposition by a chain map of sheaf complexes, and the
canonical Hom-complex-to-global-sections comparison transports the resulting
Hom-complex homology class to the global-sections pullback square. -/
@[blueprint "ext_pullback_high_pb_gamma_square"]
theorem ext_pullback_high_pb_gamma_square (W : TopCat.{0})
    (K K' L : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} W) ℤ)
    (s : (CochainComplex.singleFunctor (TopCat.Sheaf AddCommGrpCat.{0} W) 0).obj
        (TopCat.Sheaf.const W (AddCommGrpCat.of ℤ)) ⟶ K)
    (w : K' ⟶ L) (k : ℤ)
    (x : (CochainComplex.HomComplex K K').homology k) :
    (HomologicalComplex.homologyMapIso
        (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections W L) k).hom
      (HomologicalComplex.homologyMap
        (CochainComplex.HomComplex.postcompMap K w ≫
          CochainComplex.HomComplex.precompMap s L) k x) =
    HomologicalComplex.homologyMap
        (((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor W).mapHomologicalComplex
            ℤᵘᵖ).map w) k
      ((HomologicalComplex.homologyMapIso
          (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections W K') k).hom
        (HomologicalComplex.homologyMap
          (CochainComplex.HomComplex.precompMap s K') k x)) := by
  have hcomm : CochainComplex.HomComplex.postcompMap K w ≫
      CochainComplex.HomComplex.precompMap s L =
      CochainComplex.HomComplex.precompMap s K' ≫
      CochainComplex.HomComplex.postcompMap
        ((CochainComplex.singleFunctor (TopCat.Sheaf AddCommGrpCat.{0} W) 0).obj
          (TopCat.Sheaf.const W (AddCommGrpCat.of ℤ))) w := by
    apply HomologicalComplex.Hom.ext
    funext n
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro z
    dsimp [CochainComplex.HomComplex.postcompMap, CochainComplex.HomComplex.precompMap]
    simp
  rw [hcomm, HomologicalComplex.homologyMap_comp]
  have hnat := TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections_naturality W w
  have key : HomologicalComplex.homologyMap
      (CochainComplex.HomComplex.postcompMap
        ((CochainComplex.singleFunctor (TopCat.Sheaf AddCommGrpCat.{0} W) 0).obj
          (TopCat.Sheaf.const W (AddCommGrpCat.of ℤ))) w) k ≫
      (HomologicalComplex.homologyMapIso
        (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections W L) k).hom =
    (HomologicalComplex.homologyMapIso
        (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections W K') k).hom ≫
      HomologicalComplex.homologyMap
        (((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor W).mapHomologicalComplex
            ℤᵘᵖ).map w) k := by
    rw [HomologicalComplex.homologyMapIso_hom, HomologicalComplex.homologyMapIso_hom]
    exact (HomologicalComplex.homologyMap_comp
        (CochainComplex.HomComplex.postcompMap
          ((CochainComplex.singleFunctor (TopCat.Sheaf AddCommGrpCat.{0} W) 0).obj
            (TopCat.Sheaf.const W (AddCommGrpCat.of ℤ))) w)
        (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections W L).hom k).symm.trans
      ((congrArg (fun f => HomologicalComplex.homologyMap f k) hnat).trans
        (HomologicalComplex.homologyMap_comp
          (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections W K').hom
          (((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor W).mapHomologicalComplex
              ℤᵘᵖ).map w) k))
  exact ConcreteCategory.congr_hom key
    (HomologicalComplex.homologyMap (CochainComplex.HomComplex.precompMap s K') k x)

end HodgeAtoms.SheafSingular
