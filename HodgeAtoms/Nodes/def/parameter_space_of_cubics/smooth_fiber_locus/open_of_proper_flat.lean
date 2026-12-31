module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.open_of_proper_flat.fiber_smooth_iff

public section

@[blueprint "def.parameter_space_of_cubics.smooth_fiber_locus.open_of_proper_flat"]
theorem «def.parameter_space_of_cubics.smooth_fiber_locus.open_of_proper_flat»
    {X Y : AlgebraicGeometry.Scheme} (f : X ⟶ Y)
    [AlgebraicGeometry.IsProper f] [AlgebraicGeometry.Flat f]
    [AlgebraicGeometry.LocallyOfFinitePresentation f] :
    IsOpen {y : Y | AlgebraicGeometry.Smooth (f.fiberToSpecResidueField y)} := by
  classical
  let Z : Set X := (f.smoothLocus : Set X)ᶜ
  have hZ : IsClosed Z := isClosed_compl_iff.mpr f.smoothLocus.isOpen
  have himage : IsClosed (f '' Z) := (AlgebraicGeometry.Scheme.Hom.isClosedMap f) Z hZ
  have heq : {y : Y | AlgebraicGeometry.Smooth (f.fiberToSpecResidueField y)} = (f '' Z)ᶜ := by
    ext y
    change AlgebraicGeometry.Smooth (f.fiberToSpecResidueField y) ↔ y ∉ f '' Z
    rw [«def.parameter_space_of_cubics.smooth_fiber_locus.open_of_proper_flat.fiber_smooth_iff» f y]
    simp only [Set.mem_image]
    constructor
    · intro hs ⟨x, hxZ, hxy⟩
      exact hxZ (hs x hxy)
    · intro h x hxy
      by_contra hxZ
      exact h ⟨x, hxZ, hxy⟩
  rw [heq]
  exact isOpen_compl_iff.mpr himage
