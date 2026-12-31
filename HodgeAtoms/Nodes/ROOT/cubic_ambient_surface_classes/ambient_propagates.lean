module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.surface_family_contains
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.fiber_pairing_data
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.family_degree_identity
import HodgeAtoms.Nodes.ROOT.ambient_of_surface_degrees
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.surface_class_ambient

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry.Chow
open scoped Classical

namespace HodgeAtoms

/-- The degree identity forces the surface class into the canonical hyperplane line. -/
private theorem cubicFamilyCycleClass_mem_hyperplane (F : CubicSurfaceFamily)
    {b₀ b : ComplexPoint (Over.mk
      («def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom))}
    {D₀ : pointsOfDimension (pullback «def.parameter_space_of_cubics».2.2.2 b₀.left) 2}
    {D : pointsOfDimension (pullback «def.parameter_space_of_cubics».2.2.2 b.left) 2}
    (h₀ : F.Contains b₀ D₀) (ambient : cubicSurfaceClassAmbient b₀ D₀)
    (h : F.Contains b D) :
    let X := cubicFiberX b
    letI : X.left.Over (Spec (CommRingCat.of ℂ)) := ⟨X.hom⟩
    let geometry := cubicFiberGeometry b
    letI : IsClosedImmersion (cubicFiberEmbedding b).left :=
      (cubicFiberEmbedding_left b).symm ▸ geometry.2.1
    letI : AlgebraicGeometry.IsIntegral X.left := geometry.2.2.1
    letI : IsLocallyNoetherian X.left := geometry.2.2.2.1
    letI : IsProjective X.hom := geometry.2.2.2.2.1
    letI : LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ)) := geometry.2.2.2.2.2.1
    letI : Smooth X.hom := geometry.2.2.2.2.2.2.1
    letI : SmoothOfRelativeDimension 4 X.hom := geometry.2.2.2.2.2.2.2
    let T := TopCat.of (ComplexPoint X)
    let hClass := hyperplaneClass X (cubicFiberEmbedding b)
    let z := projectiveCohomologicalClass X 4 2
      ((1 : ℚ) ⊗ₜ[ℤ] cycleClass
        (⟨Function.locallyFinsuppWithin.single D.1 1,
          Chow.single_mem_cyclesOfDimension D.2⟩ : cyclesOfDimension X.left 2))
    z ∈ Submodule.span ℚ {(singularCohomologyCupPower T hClass).1 2} := by
  dsimp only
  obtain ⟨pair, Q, hs, z, hhs, hz, hI, hSym, hNorm, hPos, hQ⟩ := cubicFiberPairingData b D
  have hDegree := @cubicFamilyDegreeIdentity F b₀ b D₀ D h₀ ambient h
  have hDegreePair : 3 * pair z z = (pair z hs) ^ 2 := by
    dsimp only at hDegree
    rw [hI, hI, hz, hhs]
    with_reducible exact hDegree
  have hzEq := ambientOfSurfaceDegrees pair Q hSym hQ.1 hQ.2 hNorm hPos hDegreePair
  rw [← hz, ← hhs, hzEq]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self hs)

/-- In a flat family of integral surfaces over an irreducible smooth base, if one member has
class a rational multiple of the hyperplane square, then so does every member. -/
@[blueprint "cubic_family_ambient_propagates"]
theorem cubicFamilyAmbientPropagates (F : CubicSurfaceFamily)
    {b₀ b : ComplexPoint (Over.mk
      («def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom))}
    {D₀ : pointsOfDimension (pullback «def.parameter_space_of_cubics».2.2.2 b₀.left) 2}
    {D : pointsOfDimension (pullback «def.parameter_space_of_cubics».2.2.2 b.left) 2}
    (h₀ : F.Contains b₀ D₀) (ambient : cubicSurfaceClassAmbient b₀ D₀)
    (h : F.Contains b D) : cubicSurfaceClassAmbient b D := by
  intro i1 i2 i3 i4 i5 i6 ι i7 hι
  have hιCanonical := cubicFiberEmbedding_left b
  have hEmbedding : ι = cubicFiberEmbedding b :=
    Over.OverMorphism.ext (hι.trans hιCanonical.symm)
  clear hι
  subst ι
  intro T hClass
  have hMem := cubicFamilyCycleClass_mem_hyperplane F h₀ ambient h
  rw [Submodule.span_le]
  intro x hx
  simp only [Set.mem_singleton_iff] at hx
  rw [hx]
  change _ ∈ Submodule.span ℚ {(singularCohomologyCupPower T hClass).1 2}
  dsimp only [T, hClass]
  dsimp only at hMem
  with_reducible_and_instances exact hMem

end HodgeAtoms
