module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.comp_atlas_str_of_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.diagonal_and_marked_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.nodal_deformations_and_dimension.universal_stable_marked_curve_smooth
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Basic

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The stack of genus-zero prestable curves with `n` markings is smooth over any base `S`:
its atlas by the fine moduli schemes of stable curves with extra markings is smooth over `S`. -/
@[blueprint "prestable_curve_stack_smooth"]
theorem prestableCurveStack_smooth {S : Scheme.{u}} (n : ℕ)
    (hG : ∀ T : (Over S)ᵒᵖ, IsGroupoid ((prestableCurveStack n S).obj ⟨T⟩))
    (hS : (prestableCurveStack n S).IsStack (Scheme.fppfTopology.over S)) :
    IsSmoothOver (StackOver.ofSlice (prestableCurveStack n S) hG hS) := by
  obtain ⟨_, _, -, -, M, q, hq, -, -, A, e, he, -⟩ := diagonalAndMarkedAtlas S n
  let B : StackOver S := StackOver.ofSlice (prestableCurveStack n S) hG hS
  -- Each chart of the atlas is a fine moduli scheme of stable curves, hence smooth over `S`.
  have hsmooth : ∀ m, Smooth (M m).hom := by
    intro m
    obtain ⟨-, -, U, -⟩ := hq m
    exact universalStableMarkedCurve_smooth (n + m.val) m.property (M m) U
  -- The structure map of the atlas restricts on each chart to the structure map of the chart.
  have hchart : ∀ m, Sigma.ι (fun j => (M j).left) m ≫ e.hom ≫ B.atlasStr A = (M m).hom := by
    intro m
    obtain ⟨-, hbase, -⟩ := hq m
    obtain ⟨iso⟩ := he m
    rw [← Category.assoc]
    exact StackOver.comp_atlasStr_of_chart B A (M m).hom (q m) hbase _ iso
  have hdesc : e.hom ≫ B.atlasStr A = Sigma.desc (fun m => (M m).hom) :=
    Sigma.hom_ext _ _ (fun m =>
      (hchart m).trans (Sigma.ι_comp_desc (fun m => (M m).hom) m).symm)
  have htotal : Smooth (e.hom ≫ B.atlasStr A) := by
    have : IsZariskiLocalAtSource @Smooth := HasRingHomProperty.instIsZariskiLocalAtSource
    rw [hdesc]
    exact IsZariskiLocalAtSource.sigmaDesc (P := @Smooth) hsmooth
  exact ⟨A, (MorphismProperty.cancel_left_of_respectsIso (P := @Smooth) e.hom
    (B.atlasStr A)).mp htotal⟩

end HodgeAtoms.Stack
