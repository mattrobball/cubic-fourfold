module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_prestack
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_stack_zariski
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_stack_for_fpqc_singleton
import HodgeAtoms.Nodes.«def».stack_layer.is_stack_prop_qc_over
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.AlgebraicGeometry.Sites.Fpqc

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Bicategory

universe u

namespace HodgeAtoms.Stack

open QuotientStack

variable {S : Scheme.{u}}

/-- If `G` is affine over `S`, the slice quotient stack `[P/G]` on `Sch/S` is a stack for the
fppf topology of `Sch/S`. -/
@[blueprint "def.stack_layer.quotient_stack.slice_is_stack"]
theorem quotientSlice_isStack (G P : Over S) [GrpObj G] [ModObj G P] [IsAffineHom G.hom] :
    (quotientSlice G P).IsStack (Scheme.fppfTopology.over S) := by
  have : (quotientSlice G P).IsPrestack ((Scheme.propQCTopology @Flat.{u}).over S) := by
    rw [← Scheme.fpqcTopology_eq_propQCTopology]
    exact quotientSlice_isPrestack G P
  have : (quotientSlice G P).IsStack (Scheme.zariskiTopology.over S) :=
    quotientSlice_isStack_zariski G P
  have : IsZariskiLocalAtSource (@Flat.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  have hfpqc : (quotientSlice G P).IsStack (Scheme.fpqcTopology.over S) := by
    rw [Scheme.fpqcTopology_eq_propQCTopology]
    exact isStack_propQCTopology_over (P := @Flat.{u}) (quotientSlice G P) fun p hp _ _ =>
      @quotientSlice_isStackFor_fpqc_singleton S G P _ _ _ _ _ p _ hp _
  have hle : Scheme.fppfTopology.over S ≤ Scheme.fpqcTopology.over S := by
    intro T R hR
    rw [GrothendieckTopology.mem_over_iff] at hR ⊢
    exact Scheme.fppfTopology_le_fpqcTopology T.left hR
  exact {
    isSheaf := fun {T} M N => by
      have hsh := (hfpqc.toIsPrestack.isSheaf M N)
      rw [isSheaf_iff_isSheaf_of_type] at hsh ⊢
      refine Presieve.isSheaf_of_le _ (fun U R hR => ?_) hsh
      rw [GrothendieckTopology.mem_over_iff] at hR ⊢
      exact hle _ hR
    essSurj_of_sieve := fun R hR =>
      Pseudofunctor.IsStack.essSurj_of_sieve (quotientSlice G P) R (hle _ hR)
  }

end HodgeAtoms.Stack
