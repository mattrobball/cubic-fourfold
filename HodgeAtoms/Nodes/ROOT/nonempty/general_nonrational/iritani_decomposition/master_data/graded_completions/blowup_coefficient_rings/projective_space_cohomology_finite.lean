module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.proper_coherent_finite
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import Hironaka.Scheme.IdealSheaf.Order.Constructible
public import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.GrothendieckAbelian
import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Groupoid.Discrete
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Dual.Lemmas
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
import TauCeti.CategoryTheory.Discrete.Basic
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
import TauCeti.GroupTheory.Finiteness

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.BlowupCoefficientRings

set_option quotPrecheck false

local notation "S[" K "]" => Spec (CommRingCat.of K)
local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I

/-- The structure sheaf of the projective line over a field has finite-dimensional `H⁰` and
`H¹` over the field. -/
@[blueprint "projective_space_cohomology_finite"]
theorem projectiveSpaceCohomologyFinite (K : Type) [Field K] :
    FiniteDimensional K (Scheme.Modules.Cohomology
        (InvertibleSheaf.trivial (Pline[S[K]]).left).obj 0) ∧
      FiniteDimensional K (Scheme.Modules.Cohomology
        (InvertibleSheaf.trivial (Pline[S[K]]).left).obj 1) := by
  letI : (Pline[S[K]]).left.Over (Spec (.of K)) :=
    ⟨ProjectiveSpace.toBase (Fin 2) S[K]⟩
  haveI : IsProper ((Pline[S[K]]).left ↘ Spec (.of K)) :=
    inferInstanceAs (IsProper (ProjectiveSpace.toBase (Fin 2) S[K]))
  exact ⟨HodgeAtoms.finiteDimensional_cohomology_of_isProper K
      (Pline[S[K]]).left (InvertibleSheaf.trivial (Pline[S[K]]).left).obj 0,
    HodgeAtoms.finiteDimensional_cohomology_of_isProper K
      (Pline[S[K]]).left (InvertibleSheaf.trivial (Pline[S[K]]).left).obj 1⟩

end HodgeAtoms.BlowupCoefficientRings
