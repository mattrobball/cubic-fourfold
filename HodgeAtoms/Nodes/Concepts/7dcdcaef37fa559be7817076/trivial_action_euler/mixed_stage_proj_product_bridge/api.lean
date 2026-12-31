module

public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.mixed_stage_proj_product_bridge
import all HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.mixed_stage_proj_product_bridge
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import Oka.RingTheory.MvPolynomial.HomogeneousLocalization

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The change from lifted coordinates in the standard pair to ordinary
projective coordinates preserves every Serre twist. -/
theorem standardProjOverIso_pullback_twist (K : Type u) [Field K] (m : ℕ) (hm : 0 < m)
    (d : ℤ) :
    Nonempty ((Scheme.Modules.pullback (standardProjOverIso K m hm).hom.left).obj
      (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (m - 1 + 1)) K) d) ≅
      Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin m)) K) d) := by
  simp only [standardProjOverIso, Over.isoMk_hom_left, Proj.mapIso_hom]
  refine ⟨Proj.pullbackTwistingSheafIso _ _ (fun i : Fin (m - 1 + 1) => MvPolynomial.X i)
    (fun i => MvPolynomial.X_mem_homogeneousSubmodule_one i) ?_ d⟩
  exact Proj.iSup_basicOpen_eq_top' _ _
    (fun i => ⟨1, MvPolynomial.X_mem_homogeneousSubmodule_one i⟩)
    (MvPolynomial.adjoin_range_X_gradeZero_eq_top K (Fin (m - 1 + 1)))

end HodgeAtoms.Stack
