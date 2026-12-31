module
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.AffineRestriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.quasi_coherent_graded_algebra.grading
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.quasi_coherent_graded_algebra.res_algebra_map
public meta import HodgeAtoms.Blueprint.Attr

@[expose] public section

noncomputable section

universe u

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite DirectSum

namespace QuasiCoherentGradedAlgebra

variable {Y : Scheme.{u}} (A : QuasiCoherentGradedAlgebra Y)

/-- Quasi-coherence on affine sections: for affine opens `W ≤ W'`, the square of commutative
rings formed by `Γ(Y, W') → Γ(Y, W)`, the structure maps and the graded restriction is a
pushout, that is `Γ(W, A) = Γ(W', A) ⊗_{Γ(Y, W')} Γ(Y, W)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.quasi_coherent_graded_algebra.affine_pushout"]
theorem isPushout {W W' : Y.affineOpens} (h : W ≤ W') :
    IsPushout (Y.presheaf.map (homOfLE h).op)
      (CommRingCat.ofHom (algebraMap (Y.presheaf.obj (op W'.1)) ((⨁ n, Γ(A.obj.X n, W'.1)))))
      (CommRingCat.ofHom (algebraMap (Y.presheaf.obj (op W.1)) ((⨁ n, Γ(A.obj.X n, W.1)))))
      (CommRingCat.ofHom
        (A.obj.restrictGradedSectionsGradedHom (homOfLE h)).toRingHom) := by
  have e : (A.obj.restrictGradedSectionsGradedHom (homOfLE h)).toRingHom =
      A.obj.restrictGradedSections (homOfLE h) :=
    RingHom.ext (CommMon.restrictGradedSectionsGradedHom_apply _ _)
  rw [e]
  exact A.obj.isPushout_restrictGradedSections W'.2 W.2 h

end QuasiCoherentGradedAlgebra

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing

end
