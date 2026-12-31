module

public meta import HodgeAtoms.Blueprint.Attr

public import Hironaka.Scheme.Modules.IdealSheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Dual

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed

namespace HodgeAtoms

/-- For every proper scheme `X` over `ℂ` whose underlying space has dimension at most one, and
every invertible ideal sheaf `I ⊆ O_X`, the actual internal `O_X`-module Hom from `I.toModules`
to `O_X` is invertible as an `O_X`-module.

`X` is a scheme over `Spec ℂ` (`X.Over (Spec (CommRingCat.of ℂ))`, with `ℂ` the field `Complex`)
and the structure morphism is proper (`IsProper (X ↘ Spec (CommRingCat.of ℂ))`). The dimension
bound is `topologicalKrullDim X ≤ 1`. The ideal sheaf is `I : X.IdealSheafData`, so `I ⊆ O_X`,
and it is invertible as the `O_X`-module `I.toModules`
(`TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible`). The internal Hom is
`(ihom I.toModules).obj (SheafOfModules.unit X.ringCatSheaf)` in `X.Modules`, and the same
predicate says that this Hom is invertible. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.ideal_twist_sequence.child2"]
theorem «ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.ideal_twist_sequence.child2»
    (X : Scheme.{0}) [X.Over (Spec (CommRingCat.of ℂ))]
    [IsProper (X ↘ Spec (CommRingCat.of ℂ))]
    (hdim : topologicalKrullDim X ≤ 1)
    (I : X.IdealSheafData)
    (hI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X I.toModules) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X
      ((ihom I.toModules).obj (SheafOfModules.unit X.ringCatSheaf)) := by
  have : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) I.toModules := hI
  have hProper : IsProper (X ↘ Spec (CommRingCat.of ℂ)) := inferInstance
  -- Properness over `ℂ` and the dimension bound are the stated range. The internal Hom is the
  -- dual of an invertible sheaf, which is invertible on every scheme.
  exact (fun (_hdim : topologicalKrullDim X ≤ 1)
      (_hProper : IsProper (X ↘ Spec (CommRingCat.of ℂ))) =>
    _root_.SheafOfModules.IsInvertible.dual (R := X.sheaf) I.toModules) hdim hProper

end HodgeAtoms

attribute [blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.ideal_twist_sequence.child2"] HodgeAtoms.«ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.ideal_twist_sequence.child2»
