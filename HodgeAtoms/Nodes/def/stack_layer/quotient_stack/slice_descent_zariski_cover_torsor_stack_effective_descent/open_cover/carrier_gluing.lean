module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_descent_zariski_cover_torsor_stack_effective_descent.open_cover.carrier_gluing_over
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.CategoryTheory.Limits.Over
public noncomputable section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}} {G P : Over S} [GrpObj G] [ModObj G P]

/-- The scheme gluing data with charts the total spaces `E_i` of a descent datum `D` of `[P/G]`
along a small family of open immersions `f i : U i ⟶ T`, overlaps `E_i ×_{U_i} U_ij`, inclusions the
first projections, and transition maps `quotientSliceDescentTransition D i j`.

Exposed: the statement of `quotientSlice_openCover_structureGlue` needs the index type and
the charts of this gluing data to reduce to `I` and the total spaces. -/
@[expose, blueprint "slice_descent_zariski_cover_torsor_stack_open_cover_carrier_gluing"]
def quotientSlice_openCover_carrierGlueData
    {T : Over S} {I : Type u} {U : I → Over S} {f : ∀ i, U i ⟶ T}
    (hf : ∀ i, IsOpenImmersion (f i).left)
    (D : (quotientSlice G P).DescentData f) : Scheme.GlueData.{u} where
  toGlueData :=
    haveI : ∀ i, Mono (f i) := fun i =>
      haveI := hf i
      (Over.forget S).mono_of_mono_map (inferInstanceAs (Mono (f i).left))
    (quotientSliceDescentGlueDataOver D).mapGlueData (Over.forget S)
  f_open i j := by
    have : IsOpenImmersion (f j).left := hf j
    have h1 : IsOpenImmersion (pullback.fst (f i) (f j)).left :=
      MorphismProperty.of_isPullback
        ((IsPullback.of_hasPullback (f i) (f j)).map (Over.forget S)).flip this
    exact MorphismProperty.of_isPullback
      ((IsPullback.of_hasPullback (D.obj i).π (pullback.fst (f i) (f j))).map
        (Over.forget S)).flip h1

end HodgeAtoms.Stack
