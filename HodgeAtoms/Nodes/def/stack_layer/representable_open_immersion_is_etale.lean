module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- A representable open immersion of stacks is representable by algebraic spaces with étale
projections. -/
theorem isRepresentableWith_etale_of_representableOpenImmersion
    {F G : SchPseudofunctor.{u}} {f : F.StrongTrans G}
    (hf : representableOpenImmersion G F f) :
    IsRepresentableWith (HoldsViaSome @Etale) f := by
  refine (isRepresentableWith_iff f).mpr ⟨hf.1, hf.2.1, fun T t => ?_⟩
  obtain ⟨R, U₀, eU, hOpen⟩ := hf.2.2 T t
  refine ⟨R, (holdsViaSome_iff_exists R.toBase).mpr
    ⟨⟨U₀, eU.inv, EtaleAtlas.of_isIso eU.inv⟩, ?_⟩⟩
  have : IsOpenImmersion (yoneda.preimage (eU.inv ≫ R.toBase)) := hOpen
  exact inferInstanceAs (Etale (yoneda.preimage (eU.inv ≫ R.toBase)))

end HodgeAtoms.Stack
