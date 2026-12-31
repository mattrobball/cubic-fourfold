module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.open_of_proper_flat.fiber_smooth_iff.smooth_locus_comparison
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

set_option backward.isDefEq.respectTransparency false

public section

open CategoryTheory AlgebraicGeometry

@[blueprint "def.parameter_space_of_cubics.smooth_fiber_locus.open_of_proper_flat.fiber_smooth_iff"]
theorem «def.parameter_space_of_cubics.smooth_fiber_locus.open_of_proper_flat.fiber_smooth_iff»
    {X Y : Scheme} (f : X ⟶ Y) [Flat f] [LocallyOfFinitePresentation f] (y : Y) :
    Smooth (f.fiberToSpecResidueField y) ↔ ∀ x : X, f x = y → x ∈ f.smoothLocus := by
  let q := f.fiberToSpecResidueField y
  let i := f.fiberι y
  have hq : LocallyOfFinitePresentation q := by
    change LocallyOfFinitePresentation (f.fiberToSpecResidueField y)
    unfold Scheme.Hom.fiberToSpecResidueField
    infer_instance
  have hq_smooth : Smooth q ↔ q.smoothLocus = ⊤ :=
    Iff.symm (@Scheme.Hom.smoothLocus_eq_top_iff _ _ q hq)
  have hcomparison :=
    «def.parameter_space_of_cubics.smooth_fiber_locus.open_of_proper_flat.fiber_smooth_iff.smooth_locus_comparison» f y
  calc
    Smooth q ↔ q.smoothLocus = ⊤ := hq_smooth
    _ ↔ (TopologicalSpace.Opens.map i.base).obj (f.smoothLocus) = ⊤ :=
      Iff.of_eq (congrArg (fun U => U = ⊤) hcomparison)
    _ ↔ ∀ x : X, f x = y → x ∈ f.smoothLocus := by
      rw [← TopologicalSpace.Opens.coe_eq_univ]
      change (Set.preimage i.base (f.smoothLocus : Set X) = Set.univ) ↔ _
      rw [Set.preimage_eq_univ_iff]
      rw [f.range_fiberι y]
      change (∀ x : X, f x = y → x ∈ f.smoothLocus) ↔ _
      rfl
