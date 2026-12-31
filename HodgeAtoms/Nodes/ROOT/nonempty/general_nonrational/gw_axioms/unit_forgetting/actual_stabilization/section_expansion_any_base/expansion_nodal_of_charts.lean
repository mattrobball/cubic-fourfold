module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.AlgebraicGeometry.Curves.Node.Relative
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import Mathlib.AlgebraicGeometry.PullbackCarrier
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_projection_away

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open Limits TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.ProjectiveBundles

/-- The expansion only needs nodal charts above the support of the first ideal. -/
theorem expansionSheaf_atWorstNodal_of_charts {C S : Scheme.{u}} {f : C ⟶ S}
    (hf : AtWorstNodalOfRelativeDimensionOne f)
    (I J : C.IdealSheafData) [I.sheaf.IsFinitePresentation] [J.sheaf.IsFinitePresentation]
    (hJ : J.IsEffectiveCartier)
    (hc : ∀ x : C, x ∈ I.support →
      ∃ (W : Scheme.{u}) (e : W ⟶ projectiveBundle C (expansionSheaf C I J)),
        Etale e ∧ (∀ y, projectiveBundle.projection C (expansionSheaf C I J) y = x →
          y ∈ Set.range e) ∧ AtWorstNodalOfRelativeDimensionOne
            (e ≫ projectiveBundle.projection C (expansionSheaf C I J) ≫ f)) :
    AtWorstNodalOfRelativeDimensionOne
      (projectiveBundle.projection C (expansionSheaf C I J) ≫ f) := by
  let X := projectiveBundle C (expansionSheaf C I J)
  let p : X ⟶ C := projectiveBundle.projection C (expansionSheaf C I J)
  have chart (y : X) : ∃ (W : Scheme.{u}) (e : W ⟶ X), Etale e ∧
      y ∈ Set.range e ∧ AtWorstNodalOfRelativeDimensionOne (e ≫ p ≫ f) := by
    by_cases hy : p y ∈ I.support
    · obtain ⟨W, e, he, hit, hn⟩ := hc (p y) hy
      exact ⟨W, e, he, hit y rfl, hn⟩
    · let U : C.Opens := I.support.compl
      have hi : IsIso (pullback.snd p U.ι) :=
        expansionProjection_isIso_off_section I J hJ U.ι
          ((I.comap_eq_top_iff U.ι).mpr U.ι_preimage_self)
      refine ⟨pullback p U.ι, pullback.fst p U.ι, inferInstance, ?_, ?_⟩
      · rw [Scheme.Pullback.range_fst, U.range_ι]
        exact hy
      · rw [← Category.assoc, pullback.condition, Category.assoc]
        exact (hf.comp_of_etale U.ι).comp_of_etale (pullback.snd p U.ι)
  choose W e he hit hn using chart
  exact AtWorstNodalOfRelativeDimensionOne.of_etale_cover (p ≫ f) e
    (fun y => ⟨y, hit y⟩) hn

end HodgeAtoms.Stack
