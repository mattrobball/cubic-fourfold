module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.surface_family_contains
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.intersection_function
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.surface_class_ambient
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.fiber_pairing_data
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.family_fiber_cycle
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.family_fiber_degrees_constant
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.fiber_embedding
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.fiber_pairing_data_public.cubicFiberGeometry

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry.Chow

namespace HodgeAtoms

open scoped Classical in
/-- The constant degrees of witness fibers are the degrees of the corresponding members. -/
private theorem cubicFamilyMemberDegrees (F : CubicSurfaceFamily) :
    ∃ d e : ℚ,
      ∀ (b : ComplexPoint (Over.mk
          («def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom)))
        (D : pointsOfDimension (pullback «def.parameter_space_of_cubics».2.2.2 b.left) 2)
        (_ : F.Contains b D),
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
        let h := hyperplaneClass X (cubicFiberEmbedding b)
        let hs := (singularCohomologyCupPower T h).1 2
        let z := projectiveCohomologicalClass X 4 2
          ((1 : ℚ) ⊗ₜ[ℤ] cycleClass
            (⟨Function.locallyFinsuppWithin.single D.1 1,
              Chow.single_mem_cyclesOfDimension D.2⟩ : cyclesOfDimension X.left 2))
        let I := fourfoldIntersection X
        I z hs = d ∧ I z z = e := by
  obtain ⟨d, e, hDegrees⟩ := cubicFamilyFiberDegreesConstant F
  refine ⟨d, e, fun b D h => ?_⟩
  obtain ⟨t, ht, htD⟩ := h
  obtain ⟨j, hj, hj₁, hj₂, hCycle⟩ := cubicFamilyFiberCycle F D t ht htD
  let : IsClosedImmersion j := hj
  obtain ⟨hMixed, hSelf⟩ := hDegrees b t ht j hj₁ hj₂
  rw [hCycle] at hMixed hSelf
  with_reducible exact ⟨hMixed, hSelf⟩

/-- A vector in the line spanned by a vector of norm three satisfies the degree identity. -/
private theorem pairingDegreeOfMemSpanSingleton
    {V : Type*} [AddCommGroup V] [Module ℚ V] (pair : V →ₗ[ℚ] V →ₗ[ℚ] ℚ)
    {hs z : V} (hnorm : pair hs hs = 3) (hz : z ∈ Submodule.span ℚ {hs}) :
    3 * pair z z = (pair z hs) ^ 2 := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
  simp only [LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul, hnorm]
  ring

open scoped Classical in
/-- Ambientness places the Betti class in the canonical hyperplane-square line. -/
private theorem cubicAmbientFiberClass_mem_hyperplane
    (b : ComplexPoint (Over.mk
      («def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom)))
    (D : pointsOfDimension (pullback «def.parameter_space_of_cubics».2.2.2 b.left) 2)
    (ambient : cubicSurfaceClassAmbient b D) :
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
    let h := hyperplaneClass X (cubicFiberEmbedding b)
    let hs := (singularCohomologyCupPower T h).1 2
    let z := projectiveCohomologicalClass X 4 2
      ((1 : ℚ) ⊗ₜ[ℤ] cycleClass
        (⟨Function.locallyFinsuppWithin.single D.1 1,
          Chow.single_mem_cyclesOfDimension D.2⟩ : cyclesOfDimension X.left 2))
    z ∈ Submodule.span ℚ {hs} := by
  let geometry := cubicFiberGeometry b
  have hSpan := @ambient geometry.2.2.1 geometry.2.2.2.1 geometry.2.2.2.2.1
    geometry.2.2.2.2.2.1 geometry.2.2.2.2.2.2.1 geometry.2.2.2.2.2.2.2
    (cubicFiberEmbedding b) ((cubicFiberEmbedding_left b).symm ▸ geometry.2.1)
    (cubicFiberEmbedding_left b)
  have hMem := Submodule.span_le.mp hSpan (Set.mem_singleton _)
  dsimp only
  with_reducible_and_instances exact hMem

open scoped Classical in
/-- Bilinearity gives the degree identity on a single fiber with an ambient class. -/
private theorem cubicAmbientFiberDegreeIdentity
    (b : ComplexPoint (Over.mk
      («def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom)))
    (D : pointsOfDimension (pullback «def.parameter_space_of_cubics».2.2.2 b.left) 2)
    (ambient : cubicSurfaceClassAmbient b D) :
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
    let h := hyperplaneClass X (cubicFiberEmbedding b)
    let hs := (singularCohomologyCupPower T h).1 2
    let z := projectiveCohomologicalClass X 4 2
      ((1 : ℚ) ⊗ₜ[ℤ] cycleClass
        (⟨Function.locallyFinsuppWithin.single D.1 1,
          Chow.single_mem_cyclesOfDimension D.2⟩ : cyclesOfDimension X.left 2))
    let I := fourfoldIntersection X
    3 * I z z = (I z hs) ^ 2 := by
  dsimp only
  obtain ⟨pair, _, hs', z', hhs, hz', hpair, _, hnorm, _, _⟩ := cubicFiberPairingData b D
  have hspan : z' ∈ Submodule.span ℚ {hs'} := by
    rw [hz', hhs]
    with_reducible exact cubicAmbientFiberClass_mem_hyperplane b D ambient
  rw [← hz', ← hhs, ← hpair z' z', ← hpair z' hs']
  exact pairingDegreeOfMemSpanSingleton pair hnorm hspan

open scoped Classical in
/-- In a flat family of integral surfaces over an irreducible smooth base, the degree
identity forced by an ambient member at one fiber holds at every fiber. -/
@[blueprint "cubic_family_degree_identity"]
theorem cubicFamilyDegreeIdentity (F : CubicSurfaceFamily)
    {b₀ b : ComplexPoint (Over.mk
      («def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom))}
    {D₀ : pointsOfDimension (pullback «def.parameter_space_of_cubics».2.2.2 b₀.left) 2}
    {D : pointsOfDimension (pullback «def.parameter_space_of_cubics».2.2.2 b.left) 2}
    (h₀ : F.Contains b₀ D₀) (ambient : cubicSurfaceClassAmbient b₀ D₀)
    (h : F.Contains b D)
    : let X := cubicFiberX b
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
    let h := hyperplaneClass X (cubicFiberEmbedding b)
    let hs := (singularCohomologyCupPower T h).1 2
    let z := projectiveCohomologicalClass X 4 2
      ((1 : ℚ) ⊗ₜ[ℤ] cycleClass
        (⟨Function.locallyFinsuppWithin.single D.1 1,
          Chow.single_mem_cyclesOfDimension D.2⟩ : cyclesOfDimension X.left 2))
    let I := fourfoldIntersection X
    3 * I z z = (I z hs) ^ 2 := by
  obtain ⟨d, e, hDegrees⟩ := cubicFamilyMemberDegrees F
  obtain ⟨hMixed₀, hSelf₀⟩ := hDegrees b₀ D₀ h₀
  obtain ⟨hMixed, hSelf⟩ := hDegrees b D h
  have hConstant : 3 * e = d ^ 2 := by
    calc
      3 * e = _ := congrArg (3 * ·) hSelf₀.symm
      _ = _ := cubicAmbientFiberDegreeIdentity b₀ D₀ ambient
      _ = d ^ 2 := congrArg (· ^ 2) hMixed₀
  calc
    _ = 3 * e := congrArg (3 * ·) hSelf
    _ = d ^ 2 := hConstant
    _ = _ := congrArg (· ^ 2) hMixed.symm

end HodgeAtoms
