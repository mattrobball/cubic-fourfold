module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.homological_curve_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion_public.coneBulkGradedCompletion

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

set_option quotPrecheck false

open BlowupCoefficientRings

local notation "M[" Y "]" => ↥(projectiveEffectiveCurveHomology (Y).over)

/-- The integral Novikov degree assigned by the tangent first Chern class. -/
noncomputable def homologicalNovikovDegree (Y : SmoothProjectiveComplexVariety) : M[Y] →+ ℤ := by
  let n := TopologicalSpace.dim Y.over.left
  letI : SmoothOfRelativeDimension n Y.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
  let c₁ := (tangentFirstChernClass Y.over n).2.2.comp (projectiveEffectiveCurveHomology Y.over).subtype
  exact c₁ + c₁

/-- The joint Laurent, integral Novikov and signed bulk completion for the finite comparison,
before restricting the bulk-coordinate support to a finite set. The coefficient algebra is
`blowupLaurent ℂ (r : ℤ)`, the graded Laurent completion `ℂ[z]((a))` with `a = q^{-1/s}`,
`s = ramificationIndex r hr` (`r - 1` for even `r`, `2(r - 1)` for odd `r`, Iritani (5.11)),
`deg z = 2`, `deg q = 2(r - 1)`, so `deg a = -2` for even `r` and `-1` for odd `r`; it requires
`2 ≤ r` (at `r = 1` the formula gives `s = 0`). Coefficients are specialised to `ℂ` because `Y`
is a complex variety in Iritani's complex comparison. -/
@[blueprint "iritani_finite_homological_completion"]
noncomputable def iritaniFiniteHomologicalCompletion
    (Y : SmoothProjectiveComplexVariety) (r : ℕ) (hr : 2 ≤ r)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hL : ∀ c : M[Y], 0 ≤ homologicalCurveDegree Y L c)
    (d : {k : ℕ // 0 < k} → ℕ) :
    let laur := blowupLaurent ℂ (r : ℤ)
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    let wt := (Int.castRingHom ℝ).toAddMonoidHom.comp (homologicalCurveDegree Y L)
    ConeBulkCompletionData ℂ laur.1 laur.2.2.2.1 M[Y] (homologicalNovikovDegree Y) wt d := by
  let laur := blowupLaurent ℂ (r : ℤ)
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  let wt := (Int.castRingHom ℝ).toAddMonoidHom.comp (homologicalCurveDegree Y L)
  have hwt (c : M[Y]) : 0 ≤ wt c := by
    change 0 ≤ (homologicalCurveDegree Y L c : ℝ)
    exact_mod_cast hL c
  exact coneBulkGradedCompletion ℂ laur.1 laur.2.2.2.1
    laur.2.2.2.2.2.1 laur.2.2.2.2.2.2.1 laur.2.2.2.2.2.2.2.2.1
    M[Y] (homologicalNovikovDegree Y) wt hwt d

end HodgeAtoms
