module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.dm_etale_atlas_criterion.smooth_unramified_slicing_helpers.etale_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.dm_etale_atlas_criterion.smooth_unramified_slicing_helpers.chart_slice

/-! # Slicing a smooth morphism along an unramified relation -/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Given morphisms of schemes `s, t : W ⟶ U` with `s` smooth and `(t, s) : W ⟶ U ⨯ U` formally
unramified and locally of finite type, at any point `w : W` there is a locally of finite
presentation slice `i : Z ⟶ U` and an open subscheme `W₀` of `W ×_{t, U, i} Z` hitting `s w` along
`s` such that `W₀ ⟶ W ×_{t, U, i} Z ⟶ W ⟶ U` (via `s`) is étale. -/
@[blueprint "def.stack_layer.users.dm_realization.v1.dm_etale_atlas_criterion.smooth_unramified_slicing"]
theorem smooth_unramified_slicing {U W : Scheme.{u}} (s t : W ⟶ U)
    [Smooth s] [FormallyUnramified (prod.lift t s)] [LocallyOfFiniteType (prod.lift t s)]
    (w : W) :
    ∃ (Z : Scheme.{u}) (i : Z ⟶ U) (_ : LocallyOfFinitePresentation i)
      (W₀ : (pullback t i).Opens) (w₀ : W₀),
      s (pullback.fst t i w₀.1) = s w ∧
        Etale (W₀.ι ≫ pullback.fst t i ≫ s) := by
  obtain ⟨U', _, V, hwV, n, f, g, t', ht', hg, h₁, h₂⟩ :=
    smooth_unramified_pair_etale_chart s t w
  exact etale_chart_slice s t w U'.toScheme U'.ι V hwV t' ht' n f g hg h₁ h₂

end HodgeAtoms.Stack
