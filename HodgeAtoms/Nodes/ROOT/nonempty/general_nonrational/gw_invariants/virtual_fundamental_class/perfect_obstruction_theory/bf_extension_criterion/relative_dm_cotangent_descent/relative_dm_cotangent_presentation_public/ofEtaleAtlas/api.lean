module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofEtaleAtlas
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofEtaleAtlas

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace RelativeDmCotangentPresentation

variable {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}

/-- The target atlas of the presentation built from an étale atlas is the chosen atlas. -/
theorem ofEtaleAtlas_base (hS : IsAlgebraicStack S) (a : SmoothAtlas S.toSchPseudofunctor)
    {U : Scheme.{u}} (v : StackInGroupoids.Hom (schemeStack U) X)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
    (hsurj : IsRepresentableWith (HoldsViaSome @Surjective) v) :
    (ofEtaleAtlas (f := f) hS a v hv hsurj).base = a := by rfl

end RelativeDmCotangentPresentation
end HodgeAtoms.Stack
