module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_descent_zariski_cover_torsor_stack_effective_descent.open_cover.transition
public import Mathlib.CategoryTheory.GlueData
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_descent_zariski_cover_torsor_stack_effective_descent.open_cover.transition.api
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_descent_zariski_cover_torsor_stack_effective_descent.open_cover.transport.api
public noncomputable section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}} {G P : Over S} [GrpObj G] [ModObj G P]

/-- The gluing data in `Over S` with charts the total spaces `E_i` of a descent datum `D` of `[P/G]`
along a small family of monomorphisms `f i : U i ⟶ T`, overlaps `E_i ×_{U_i} U_ij`, inclusions the
first projections, and transition maps `quotientSliceDescentTransition D i j`.

Exposed: `quotientSlice_openCover_carrierGlueData` is built from it, and the statement of
`quotientSlice_openCover_structureGlue` needs its index type and charts to reduce. -/
@[expose, blueprint "quotient_slice_descent_carrier_glue_data_over"]
def quotientSliceDescentGlueDataOver {T : Over S} {I : Type u} {U : I → Over S} {f : ∀ i, U i ⟶ T}
    [∀ i, Mono (f i)] (D : (quotientSlice G P).DescentData f) : GlueData (Over S) where
  J := I
  U i := (D.obj i).E
  V ij := pullback (D.obj ij.1).π (pullback.fst (f ij.1) (f ij.2))
  f i j := pullback.fst (D.obj i).π (pullback.fst (f i) (f j))
  t i j := quotientSliceDescentTransition D i j
  t_id i := by
    rw [← cancel_mono (pullback.fst (D.obj i).π (pullback.fst (f i) (f i))),
      quotientSliceDescentTransition_fst, Category.id_comp]
    have h : pullback.snd (D.obj i).π (pullback.fst (f i) (f i)) ≫ pullback.snd (f i) (f i) =
        pullback.fst (D.obj i).π (pullback.fst (f i) (f i)) ≫ (D.obj i).π := by
      rw [← fst_eq_snd_of_mono_eq, pullback.condition]
    simp only [h]
    exact quotientSliceDescentTransport_self D _
  t' i j k := pullback.lift
    (pullback.lift
      (pullback.fst _ _ ≫ quotientSliceDescentTransition D i j ≫ pullback.fst _ _)
      (pullback.lift (pullback.fst _ _ ≫ pullback.snd _ _ ≫ pullback.snd _ _)
        (pullback.snd _ _ ≫ pullback.snd _ _ ≫ pullback.snd _ _) (by
          have h := pullback.condition (f := pullback.fst (D.obj i).π (pullback.fst (f i) (f j)))
            (g := pullback.fst (D.obj i).π (pullback.fst (f i) (f k)))
          have h' := h =≫ ((D.obj i).π ≫ f i)
          simp only [Category.assoc] at h' ⊢
          rw [← pullback.condition, ← pullback.condition, ← pullback.condition_assoc,
            ← pullback.condition_assoc, h'])) (by
        rw [quotientSliceDescentTransition_fst, Category.assoc, quotientSliceDescentTransport_π,
          pullback.lift_fst]))
    (pullback.fst _ _ ≫ quotientSliceDescentTransition D i j) (by
      rw [pullback.lift_fst, Category.assoc])
  t_fac i j k := pullback.lift_snd _ _ _
  cocycle i j k := by
    rw [← cancel_mono (pullback.fst (pullback.fst (D.obj i).π (pullback.fst (f i) (f j)))
        (pullback.fst (D.obj i).π (pullback.fst (f i) (f k)))),
      ← cancel_mono (pullback.fst (D.obj i).π (pullback.fst (f i) (f j)))]
    simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_snd,
      pullback.lift_snd_assoc, Category.id_comp, quotientSliceDescentTransition_fst,
      quotientSliceDescentTransition_snd_assoc, quotientSliceDescentTransport_comp,
      pullbackSymmetry_hom_comp_snd]
    rw [quotientSliceDescentTransport_trans, quotientSliceDescentTransport_trans]
    · convert quotientSliceDescentTransport_self D _ using 2
      · rw [pullback.condition, Category.assoc,
          ← pullback.condition (f := (D.obj i).π) (g := pullback.fst (f i) (f j))]
        exact pullback.condition_assoc _
    · rw [Category.assoc, Category.assoc, ← pullback.condition (f := f i) (g := f j)]
      simp only [Category.assoc]
    · rw [Category.assoc, Category.assoc, ← pullback.condition (f := f i) (g := f k)]
      simp only [Category.assoc]
      rw [← pullback.condition_assoc (f := (D.obj i).π) (g := pullback.fst (f i) (f j)),
        ← pullback.condition_assoc (f := (D.obj i).π) (g := pullback.fst (f i) (f k))]
      exact (pullback.condition_assoc _).symm

end HodgeAtoms.Stack
