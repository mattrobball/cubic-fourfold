module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.projective_space_homological_cycle_nonzero
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.projective_cohomological_cycle_nonzero_iff_homological
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_cycle_transport_of_iso
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild4_public.projectiveSpace_fin_isIntegral
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
import Mathlib.Algebra.Lie.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.ModelTheory.Basic

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory

namespace HodgeAtoms

/-- For a smooth projective complex fourfold isomorphic over `ℂ` to `ℙ⁴`, the rational
cohomological cycle-class map in degree two is nonzero. -/
@[blueprint "projective_space_cohomological_cycle_nonzero"]
theorem projectiveSpaceCohomologicalCycleNonzero
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
    [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))]
    [Smooth X.hom] [SmoothOfRelativeDimension 4 X.hom]
    [T2Space (ComplexPoint X)]
    [∀ U : TopologicalSpace.Opens (ComplexPoint X), ParacompactSpace U]
    (e : X.left ≅ _root_.ProjectiveSpace (Fin 5) (Spec (CommRingCat.of ℂ)))
    (he : e.hom ≫ ProjectiveSpace.toBase (Fin 5) (Spec (CommRingCat.of ℂ)) = X.hom) :
    ∃ c, projectiveCohomologicalClass X 4 2 c ≠ 0 := by
  letI : LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType X.hom)
  let P : Over (Spec (CommRingCat.of ℂ)) :=
    Over.mk (ProjectiveSpace.toBase (Fin 5) (Spec (CommRingCat.of ℂ)))
  letI : AlgebraicGeometry.IsIntegral P.left := by
    change AlgebraicGeometry.IsIntegral (_root_.ProjectiveSpace (Fin 5) (Spec (CommRingCat.of ℂ)))
    exact HodgeAtoms.TwistInvariance.projectiveSpace_fin_isIntegral ℂ 4
  letI : IsProjective P.hom := by
    constructor
    refine ⟨{
      ambientDimension := 4
      immersion := 𝟙 P.left
      immersion_toBase := by simp [P]
    }⟩
  letI : LocallyOfFiniteType P.hom := inferInstance
  letI : LocallyOfFiniteType (P.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType P.hom)
  letI : IsLocallyNoetherian P.left :=
    LocallyOfFiniteType.isLocallyNoetherian (P.left ↘ Spec (CommRingCat.of ℂ))
  letI : SmoothOfRelativeDimension 4 P.hom :=
    HodgeAtoms.projective_space_smooth_relative_dimension 4
  letI : Smooth P.hom := SmoothOfRelativeDimension.smooth 4 P.hom
  have hP : ∃ c, projectiveCohomologicalClass P 4 2 c ≠ 0 := by
    obtain ⟨c, hc⟩ := HodgeAtoms.projectiveSpaceHomologicalCycleNonzero
    exact ⟨c,
      (HodgeAtoms.projectiveCohomologicalCycleNonzero_iff_homological P c).2 hc⟩
  let ePX : P ≅ X := Over.isoMk e.symm (by
    dsimp [P]
    calc
      e.symm.hom ≫ X.hom = e.inv ≫ X.hom := rfl
      _ = e.inv ≫ (e.hom ≫ ProjectiveSpace.toBase (Fin 5) (Spec (CommRingCat.of ℂ))) :=
        by rw [← he]
      _ = ProjectiveSpace.toBase (Fin 5) (Spec (CommRingCat.of ℂ)) := by
        simp [Category.assoc])
  obtain ⟨c, hc⟩ := hP
  let f := (fourfoldIsoSingularCohomologyEquiv P X 4 ePX).symm
  have htransport := fourfoldCycleTransport_of_iso P X ePX
  have hmem : f (projectiveCohomologicalClass P 4 2 c) ∈
      LinearMap.range (projectiveCohomologicalClass X 4 2) := by
    apply htransport
    exact Submodule.mem_map.mpr
      ⟨projectiveCohomologicalClass P 4 2 c, ⟨c, rfl⟩, rfl⟩
  obtain ⟨d, hd⟩ := hmem
  refine ⟨d, ?_⟩
  intro hd0
  apply hc
  exact f.injective (by simpa using hd.symm.trans hd0)

end HodgeAtoms
