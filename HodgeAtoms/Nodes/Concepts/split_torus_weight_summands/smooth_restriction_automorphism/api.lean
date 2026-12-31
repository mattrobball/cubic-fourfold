module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smooth_restriction_automorphism
import all HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smooth_restriction_automorphism

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Unfolding equation for `smoothDerivedRestrictionAutomorphism` as a lifted natural isomorphism
on the derived category. -/
theorem smoothDerivedRestrictionAutomorphism_def {X Z : StackInGroupoids.{u}}
    {p : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    (hp : IsRepresentableWith (HoldsViaSome @Smooth) p)
    (hX : IsDeligneMumford X) (τ : p ≅ p)
    [HasDerivedCategory.{u + 1} (DifferentialStackModules X)] :
    let R := chartStructureSheaf Z.toSchPseudofunctor @Smooth
    letI := HasDerivedCategory.standard (SheafOfModules.{u + 1} R)
    let h := smoothAtlasModuleRestriction p hp hX
    let F := h.choose
    letI : F.Additive := h.choose_spec.1
    letI : Limits.PreservesFiniteLimits F := h.choose_spec.2.1
    letI : Limits.PreservesFiniteColimits F := h.choose_spec.2.2.1
    let θ : F ≅ F := (smoothRestrictionAutomorphism_exists hp hX τ).choose
    let c := ComplexShape.up ℤ
    smoothDerivedRestrictionAutomorphism hp hX τ =
      Localization.liftNatIso DerivedCategory.Q
        (HomologicalComplex.quasiIso (SheafOfModules.{u + 1} R) c)
        (F.mapHomologicalComplex c ⋙ DerivedCategory.Q)
        (F.mapHomologicalComplex c ⋙ DerivedCategory.Q)
        F.mapDerivedCategory F.mapDerivedCategory
        (Functor.isoWhiskerRight (NatIso.mapHomologicalComplex θ c) DerivedCategory.Q) := by
  rfl

end HodgeAtoms.Stack
