module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class.determinant_line
import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class.line_complex_class
import HodgeAtoms.Nodes.«def».iritani.complex_vector_bundle_grothendieck_chern.first_class_determinant
import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points.api
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_vector_bundle_first_chern_class_eq_determinant
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

/-- The first Grothendieck Chern class of the topological bundle of a finite locally free sheaf of
constant rank is the complex image of its algebraic first Chern class. -/
@[blueprint "algebraic_bundle_chern_class.first"]
theorem algebraicBundleChernClass_one
    (Y : Over (Spec (CommRingCat.of ℂ))) (d r : ℕ) [SmoothOfRelativeDimension d Y.hom]
    [IsProjective Y.hom] [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
    (E : FiniteLocallyFreeSheaf.FixedRank Y.left r)
    (i : Fin (Module.finrank ℂ (Fin r → ℂ) + 1)) (hi : i.1 = 1) :
    algebraicBundleChernClass Y r E ℂ i =
      DirectSum.of (fun n : ℕ => ((TopCat.of (ComplexPoint Y)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 2
        (complexIntegralClass (TopCat.of (ComplexPoint Y)) 2
          (algebraicVectorBundleFirstChernClass Y d r E)) := by
  haveI : CompactSpace (ComplexPoint Y) := IsProjective.complexPoint_compactSpace
  obtain ⟨a, ha⟩ := exists_covering_topologicalVectorBundleOnPointsAtlas Y r E
  have h : 1 < Module.finrank ℂ (Fin r → ℂ) + 1 := by
    have := i.2
    omega
  obtain rfl : i = ⟨1, h⟩ := Fin.ext hi
  rw [algebraicBundleChernClass_eq Y r E a ℂ]
  have hs := masterNormalChernClass_spec (ComplexPoint Y) (Fin r → ℂ)
    (topologicalVectorBundleOnPoints Y r E a).Fiber ℂ
  refine (grothendieck_first_chern_class_determinant (ComplexPoint Y) (Fin r → ℂ)
    (topologicalVectorBundleOnPoints Y r E a).Fiber ℂ _ hs.1 hs.2.1 hs.2.2 h).trans ?_
  let N := (FiniteLocallyFreeSheaf.determinant Y.left r).obj E
  have hR : complexIntegralClass (TopCat.of (ComplexPoint Y)) 2
      (algebraicVectorBundleFirstChernClass Y d r E) =
        -algebraicLineBundleComplexFirstChern Y N :=
    (congrArg _ (algebraicVectorBundleFirstChernClass_eq_determinant Y d r E)).trans
      (complexIntegralClass_algebraicLineBundleFirstChernClass Y d N)
  have e := topologicalVectorBundleOnPoints_firstChernClass Y r E a ha
  rw [generalAnalyticLineBundle_eq,
    TauCeti.firstChernClass_eq_lineFirstChernClass (F := ℂ) (Module.finrank_self ℂ)] at e
  have hL := (congrArg (fun q => singularCohomologyULiftEquiv ℂ (TopCat.of (ComplexPoint Y)) 2
    ((singularCoefficientChange (Int.castRingHom ℂ) (TopCat.of (ComplexPoint Y))).1.2 2 q)) e).trans
      (algebraicLineBundleComplexFirstChern_eq Y N).symm
  have hL' := (singularCohomologyULiftEquiv_apply ℂ (TopCat.of (ComplexPoint Y)) 2 _).symm.trans hL
  exact ((congrArg (fun q => -DirectSum.of (fun n : ℕ => ((TopCat.of (ComplexPoint Y)).singularCohomology
    (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 2 q) hL').trans
      (map_neg _ _).symm).trans (congrArg _ hR.symm)

end HodgeAtoms
