module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import TauCeti.AlgebraicGeometry.ProjectiveBundle.RankOne
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_bundle_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_top_invertible

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open Limits TauCeti.AlgebraicGeometry.ProjectiveBundles

/-- Any flat chart avoiding the first ideal's support trivializes the expansion projection. -/
theorem expansionProjection_isIso_off_section {C U : Scheme.{u}} (I J : C.IdealSheafData)
    [I.sheaf.IsFinitePresentation] [J.sheaf.IsFinitePresentation] (hJ : J.IsEffectiveCartier)
    (t : U ⟶ C) [Flat t] (ht : I.comap t = ⊤) :
    IsIso (pullback.snd (projectiveBundle.projection C (expansionSheaf C I J)) t) := by
  have hK := (Scheme.IdealSheafData.isEffectiveCartier_top U).isInvertible_sheaf
  have hL := (hJ.comap t).isInvertible_sheaf
  have hKt := Scheme.Modules.isFinitePresentation_of_isInvertible (⊤ : U.IdealSheafData).sheaf
  have hLt := Scheme.Modules.isFinitePresentation_of_isInvertible (J.comap t).sheaf
  obtain ⟨q, sq⟩ := expansionSheaf_projectiveBundle_isPullback t I J ⊤ (J.comap t) ht rfl
  have hi := expansionSheaf_top_isInvertible (J.comap t) (hJ.comap t)
  have hp : IsIso (projectiveBundle.projection U (expansionSheaf U ⊤ (J.comap t))) :=
    projectiveBundle.isIso_projection_of_isInvertible
  rw [← sq.isoPullback_inv_snd]
  infer_instance

end HodgeAtoms.Stack
