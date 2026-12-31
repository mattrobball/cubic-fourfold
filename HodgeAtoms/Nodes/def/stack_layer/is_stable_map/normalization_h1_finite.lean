module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.proper_structure_h1_finite
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.normalization_point_finite
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Normalization
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.RingTheory.Nagata

/-!
# Finite `H¹` on the normalization of a point closure of a proper scheme over a field

For `X` proper over a field `K` and a point `x` of `X`, the normalization `X̃` of `X` in `κ(x)`,
viewed over `K` through `X̃ ⟶ X ⟶ Spec K`, has finite-dimensional `H¹(X̃, 𝒪)`. This is the
finiteness that the genus in `def.stack_layer.is_stable_map.iff_log_canonical` needs, for the normalization of an
irreducible component of a geometric fibre (`x` its generic point).
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- Let `K` be a field, `p : X ⟶ Spec K` a proper morphism and `x` a point of `X`. Let
`ν : X̃ ⟶ X` be the relative normalization of `Spec κ(x) ⟶ X`, and view `X̃` over `K` through
`ν ≫ p`. Then `H¹(X̃, 𝒪_X̃)` is a finite-dimensional `K`-vector space. -/
@[blueprint "def.stack_layer.is_stable_map.normalization_h1_finite"]
theorem finiteDimensional_cohomology_one_normalization_fromSpecResidueField (K : Type u)
    [Field K] {X : Scheme.{u}} (p : X ⟶ Spec (.of K)) [IsProper p] (x : X) :
    letI : (X.fromSpecResidueField x).normalization.Over (Spec (.of K)) :=
      ⟨(X.fromSpecResidueField x).fromNormalization ≫ p⟩
    FiniteDimensional K (Scheme.Modules.Cohomology
      (InvertibleSheaf.trivial (X.fromSpecResidueField x).normalization).obj 1) :=
  letI : (X.fromSpecResidueField x).normalization.Over (Spec (.of K)) :=
    ⟨(X.fromSpecResidueField x).fromNormalization ≫ p⟩
  have : IsFinite (X.fromSpecResidueField x).fromNormalization :=
    isFinite_fromNormalization_fromSpecResidueField K p x
  have : IsProper ((X.fromSpecResidueField x).normalization ↘ Spec (.of K)) :=
    inferInstanceAs (IsProper ((X.fromSpecResidueField x).fromNormalization ≫ p))
  finiteDimensional_cohomology_one_structureSheaf_of_isProper K _

end HodgeAtoms
