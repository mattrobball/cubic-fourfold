module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.Cohomology.SupportHypercohomology
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.SubdivisionCochain
public import HodgeConjecture.Lemmas.AlgebraicTopology.Sheaf.FlasqueExtendNat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_constant_sheaf_complexification_equiv.complex_sheaf_singular_equiv.singularHeadComparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_constant_sheaf_complexification_equiv.complex_sheaf_singular_equiv.singularHeadComparison

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular TopologicalSpace

namespace HodgeAtoms.TwistInvariance

set_option maxRecDepth 4096 in
/-- Formula for the complex head comparison after passage to sheafified global cochains. -/
@[blueprint "betti_constant_sheaf_complexification_equiv.coefficient_map_compatibility.constant_sheaf_to_raw.complex_global_sections"]
theorem singularHeadComparison_globalSections
    (X : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (x : Hypercohomology X (constantFieldSheafComplexInt ℂ X) (n : ℤ)) :
    let T : TopCat.{0} := TopCat.of (ComplexPoint X)
    let G := TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor T
    letI : G.Additive :=
      (fun (Y : TopCat.{0}) => (inferInstance :
        (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y).Additive)) T
    let S := singularCochainSheafComplex ℂ T
    let e := HomologicalComplex.mapExtendCanonicalIso G S ComplexShape.embeddingUpNat
    let K := globalSingularCochainSheafComplex ℂ T
    let eH := K.extendHomologyIso ComplexShape.embeddingUpNat (j := n) rfl
    let hFlasque : ∀ j, ((singularCochainSheafComplexInt X ℂ).X j).IsFlasque := by
      let : T2Space (ComplexPoint X) := IsProjective.complexPoint_t2Space
      let : ∀ U : Opens (ComplexPoint X), ParacompactSpace U :=
        ComplexPoint.openParacompactSpace X
      exact TopCat.Sheaf.extendNat_term_isFlasque S fun m =>
        singularCochainSheaf_isFlasque_of_opens_paracompact (R := ℂ) (X := T) m
    HomologicalComplex.homologyMap (topOpenToGlobalSingularCochainSheafComplex ℂ T) n
        (ordinarySingularCohomologyEquivGlobalRaw ℂ T n
          (singularHeadComparison ℂ X n (hypercohomologyAddEquivConstantCohomology ℂ X n x))) =
      eH.hom (HomologicalComplex.homologyMap e.hom (n : ℤ)
        (hypercohomologyAddEquivGlobalSections X (singularCochainSheafComplexInt X ℂ) 0
          hFlasque (n : ℤ)
          (hypercohomologyMap X (constantsToSingularCochainComplexInt X ℂ) (n : ℤ) x))) := by
  intro T G S e K eH hFlasque
  let : T2Space (ComplexPoint X) := IsProjective.complexPoint_t2Space
  let : ∀ U : Opens (ComplexPoint X), ParacompactSpace U :=
    ComplexPoint.openParacompactSpace X
  let q := topOpenToGlobalSingularCochainSheafComplex ℂ T
  let : QuasiIso q := topOpenToGlobalSingularCochainSheafComplex_quasiIso_univ ℂ T
  let v := (asIso (HomologicalComplex.homologyMap q n)).addCommGroupIsoToAddEquiv
  let r := ordinarySingularCohomologyEquivGlobalRaw ℂ T n
  let u := hypercohomologyAddEquivConstantCohomology ℂ X n
  let b := hypercohomologyAddEquivGlobalSections X (singularCochainSheafComplexInt X ℂ)
    0 hFlasque (n : ℤ)
  let a := hypercohomologyMap X (constantsToSingularCochainComplexInt X ℂ) (n : ℤ)
  -- Forgetting and evaluating at the top open is the global sections functor.
  -- Its reflexive comparison on complexes contributes just the extended identity.
  let D := ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat
  let t := fun y => eH.hom (HomologicalComplex.homologyMap (e.hom ≫ D.map (𝟙 K))
    (n : ℤ) (b (a y)))
  have cancel (y : K.homology n) : v (r (r.symm (v.symm y))) = y :=
    (congrArg v (r.apply_symm_apply _)).trans (v.apply_symm_apply y)
  have he : e.hom ≫ D.map (𝟙 K) = e.hom :=
    (congrArg (fun f : D.obj K ⟶ D.obj K => e.hom ≫ f) (D.map_id K)).trans
      (Category.comp_id e.hom)
  exact (cancel (t (u.symm (u x)))).trans ((congrArg t (u.symm_apply_apply x)).trans
    (congrArg (fun f : TopCat.Sheaf.globalSectionsComplexInt T
        (singularCochainSheafComplexInt X ℂ) ⟶ D.obj K =>
      eH.hom (HomologicalComplex.homologyMap f (n : ℤ) (b (a x)))) he))

end HodgeAtoms.TwistInvariance

end
