module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Étale representability implies smooth representability using the same presentations. -/
lemma repEtale_to_repSmooth {F G : SchPseudofunctor.{u}} (φ : F.StrongTrans G)
    (hφ : IsRepresentableWith (HoldsViaSome @Etale) φ) :
    IsRepresentableWith (HoldsViaSome @Smooth) φ := by
  refine ⟨hφ.1, hφ.2.1, fun T t => ?_⟩
  obtain ⟨R, π, hπ⟩ := hφ.2.2 T t
  have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
  exact ⟨R, π, inferInstance⟩

end HodgeAtoms.Stack
