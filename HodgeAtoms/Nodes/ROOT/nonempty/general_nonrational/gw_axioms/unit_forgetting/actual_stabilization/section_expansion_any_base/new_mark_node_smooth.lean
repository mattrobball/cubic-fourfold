module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.nodal_mark_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.mark_smooth_collision
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.marking_ideal_support
import TauCeti.AlgebraicGeometry.Morphisms.Separated

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.ProjectiveBundles

/-- At a node of a fibre the new section of the expansion, on which the second summand of the
presentation vanishes, is a smooth point. -/
theorem expansionSheaf_newMark_smooth_of_node {S : Scheme.{u}} {n : ℕ} (P : PointedPrestableFamily S n)
    {δ : S ⟶ P.total} (hδ : δ ≫ P.toBase = 𝟙 S) [δ.ker.sheaf.IsFinitePresentation]
    [(∏ j, (P.marking j).ker).sheaf.IsFinitePresentation]
    [LocallyOfFinitePresentation (projectiveBundle.projection P.total
      (expansionSheaf P.total δ.ker (∏ j, (P.marking j).ker)) ≫ P.toBase)]
    (t : S ⟶ projectiveBundle P.total (expansionSheaf P.total δ.ker (∏ j, (P.marking j).ker)))
    (ht : t ≫ projectiveBundle.projection P.total
      (expansionSheaf P.total δ.ker (∏ j, (P.marking j).ker)) = δ)
    (h0 : (Scheme.Modules.pullback t).map ((Scheme.Modules.pullback
          (projectiveBundle.projection P.total (expansionSheaf P.total δ.ker (∏ j, (P.marking j).ker)))).map
        (biprod.inr ≫ cokernel.π (expansionSheafMap P.total δ.ker (∏ j, (P.marking j).ker)) ≫
          eqToHom (expansionSheaf_def P.total δ.ker (∏ j, (P.marking j).ker)).symm) ≫
        projectiveBundle.universalQuotient P.total
          (expansionSheaf P.total δ.ker (∏ j, (P.marking j).ker))) = 0)
    (s : S) (hs : δ s ∉ P.toBase.smoothLocus) (hm : ∀ i, δ s ≠ P.marking i s) :
    t s ∈ (projectiveBundle.projection P.total
      (expansionSheaf P.total δ.ker (∏ j, (P.marking j).ker)) ≫ P.toBase).smoothLocus := by
  obtain ⟨K, _, _, z, hz⟩ := exists_spec_isAlgClosed S s
  have hcl : IsClosedImmersion δ :=
    δ.isClosedImmersion_of_comp_eq_id hδ
  have hd : (default : Spec (.of K)) = IsLocalRing.closedPoint K := Subsingleton.elim _ _
  have hzs : z default = s := by
    rw [hd]
    exact hz
  have hj : δ s ∉ (∏ j, (P.marking j).ker).support := by
    intro h
    obtain ⟨i, hi⟩ := (mem_markingIdeal_support_iff P hδ s).mp h
    exact hm i hi
  have hsm := expansionSheaf_nodal_mark_smooth P.toBase
    PrestableFamily.atWorstNodalOfRelativeDimensionOne hδ (∏ j, (P.marking j).ker) z
    (by rw [hzs]; exact hj) t ht h0
  rwa [hzs] at hsm

end HodgeAtoms.Stack
