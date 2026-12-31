module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.quasi_coherent_graded_algebra.sections

@[expose] public section

noncomputable section

universe u

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite DirectSum

namespace QuasiCoherentGradedAlgebra

variable {Y : Scheme.{u}} (A : QuasiCoherentGradedAlgebra Y)

theorem res_algebraMap {W W' : Y.affineOpens} (h : W ≤ W') (r : Γ(Y, W'.1)) :
    A.obj.restrictGradedSectionsGradedHom (homOfLE h)
        (algebraMap Γ(Y, W'.1) ((⨁ n, Γ(A.obj.X n, W'.1))) r) =
      algebraMap Γ(Y, W.1) ((⨁ n, Γ(A.obj.X n, W.1))) ((Y.presheaf.map (homOfLE h).op).hom r) := by
  exact (CommMon.restrictGradedSectionsGradedHom_apply _ _ _).trans
    (A.obj.restrictGradedSections_algebraMap (homOfLE h) r)

end QuasiCoherentGradedAlgebra

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing

end
