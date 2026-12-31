module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_site_functor
import all HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_site_functor
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.etale_chart_hom_underlying_iso

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The chart of an open `O` of `U` maps to the chart of `U` by the inclusion of `O`, and this map is
an isomorphism of charts when `O` is all of `U`. -/
theorem exists_zariskiRestrictionSiteFunctor_hom (Y : SchPseudofunctor.{u}) (U : Scheme.{u})
    (a : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).StrongTrans Y)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a) (O : U.Opens) :
    ∃ e : (zariskiRestrictionSiteFunctor Y U a ha).obj O ⟶ ⟨AlgSpace.ofScheme.obj U, a, ha⟩,
      e.φ = AlgSpace.ofScheme.map O.ι ∧ (O = ⊤ → IsIso e) := by
  refine ⟨⟨AlgSpace.ofScheme.map O.ι, Iso.refl _⟩, rfl, ?_⟩
  rintro rfl
  have h : IsIso (⊤ : U.Opens).ι := by
    rw [← Scheme.topIso_hom]
    infer_instance
  have : IsIso (AlgSpace.ofScheme.map (⊤ : U.Opens).ι) := inferInstance
  exact @etaleSiteHom_isIso_of_underlying_isIso _ _ _ _ _ this

end HodgeAtoms.Stack
