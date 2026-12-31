module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.tensorPow_linearization
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.tensorPow_linearization

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Scheme.Modules

universe u

namespace HodgeAtoms

/-- The pulled-back tensor-power isomorphism, followed by the comparison for the second
pullback, is the comparison for the first pullback followed by the tensor power of the
given isomorphism. -/
theorem tensorPowPullbackIso_hom_comparison {X GX : Scheme.{u}} (a q : GX ⟶ X)
    (E : X.Modules) (d : ℕ) (φ : (pullback a).obj E ≅ (pullback q).obj E) :
    (tensorPowPullbackIso a q E d φ).hom ≫ pullbackTensorPowComparison q E d =
      pullbackTensorPowComparison a E d ≫ TauCeti.tensorPowMap φ.hom d := by
  simp [tensorPowPullbackIso]

end HodgeAtoms
