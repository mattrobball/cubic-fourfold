module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.BaseChange

@[expose] public section

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Graded HomogeneousIdeal TopologicalSpace

namespace HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra

universe u

/-- Quasi-coherent restriction makes the canonical pullback map an isomorphism. -/
@[blueprint "def.relative_proj_serre_twist_algebra.base_restriction_iso.base_restriction_map_isIso"]
theorem baseRestrictionMap_isIso {S : Scheme.{u}}
    (A : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.QuasiCoherentGradedAlgebra S)
    (U V : S.affineOpens) (h : V ≤ U) (n : ℤ) :
    IsIso (Proj.pullbackTwistingSheafMap (A.obj.restrictGradedSectionsGradedHom (homOfLE h))
      (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.irrelevant_le_map A h) n) := by
  let f := A.obj.restrictGradedSectionsGradedHom (homOfLE h)
  let R := Γ(S, U.1)
  let Sc := Γ(S, V.1)
  let Bt := A.sections V
  let : Algebra R Sc := (S.presheaf.map (homOfLE h).op).hom.toAlgebra
  let : Algebra R Bt := ((algebraMap Sc Bt).comp (algebraMap R Sc)).toAlgebra
  have : IsScalarTower R Sc Bt := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hf : ∀ r : R, f (algebraMap R (A.sections U) r) = algebraMap R Bt r :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.QuasiCoherentGradedAlgebra.res_algebraMap A h
  have hbc : IsBaseChange Sc
      ({ toRingHom := f.toRingHom, commutes' := hf } : A.sections U →ₐ[R] Bt).toLinearMap := by
    let : Algebra (A.sections U) Bt := f.toRingHom.toAlgebra
    have : IsScalarTower R (A.sections U) Bt :=
      IsScalarTower.of_algebraMap_eq fun r => (hf r).symm
    have hpush : Algebra.IsPushout R Sc (A.sections U) Bt :=
      CommRingCat.isPushout_iff_isPushout.mp
        (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.QuasiCoherentGradedAlgebra.isPushout A h)
    exact hpush.out
  exact Proj.isIso_pullbackTwistingSheafMap_of_isBaseChange f
    (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.irrelevant_le_map A h) hf hbc n

/-- Restrict the existing Serre twisting sheaf along the relative Proj transition. The affine
section algebra used by the grading is the library instance from
`CategoryTheory.CommMon.gAlgebraSections` (via `QuasiCoherentGradedAlgebra.algebraSections`),
repointed off the retired `QuasiCoherentGradedAlgebra.algebra`. The affine grading is the
library grading `CategoryTheory.CommMon.gradedSectionsGrading` (via `A.obj.gradedSectionsGrading`,
kept folded as `A.grading`), repointed off the retired `QuasiCoherentGradedAlgebra.gradedAlgebra`.
The grading's carrier `A.sections` is the domain of
`TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.gradedSectionsEquiv`. -/
@[blueprint "def.relative_proj_serre_twist_algebra.base_restriction_iso"]
noncomputable def base_restriction_iso {S : Scheme.{u}}
    (A : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.QuasiCoherentGradedAlgebra S)
    (U V : S.affineOpens) (h : V ≤ U) (n : ℤ) :
    (Scheme.Modules.pullback
      ((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.relativeGluingData A).functor.map
        (homOfLE h))).obj
      (Proj.twistingSheaf (A.obj.gradedSectionsGrading U.1) n) ≅
      Proj.twistingSheaf (A.obj.gradedSectionsGrading V.1) n := by
  exact @asIso _ _ _ _ (Proj.pullbackTwistingSheafMap (A.obj.restrictGradedSectionsGradedHom (homOfLE h))
    (private_decl% (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.irrelevant_le_map A h)) n)
    (baseRestrictionMap_isIso A U V h n)

end HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra

end
