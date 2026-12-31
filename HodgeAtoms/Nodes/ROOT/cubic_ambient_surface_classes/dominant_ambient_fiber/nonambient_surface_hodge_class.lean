module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.surface_class_ambient
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveParacompact
public import Other.AlgebraicGeometry.Hodge.Filtration
public import Other.AlgebraicGeometry.Cohomology.SingularComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.cycle_class_hodge.cycle_class_type_pp
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.chosen_witness_transport_direct
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.fiber_embedding
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.fiber_pairing_data_public.cubicFiberGeometry
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import TauCeti.Topology.Sheaves.Flasque.Basic

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct

namespace HodgeAtoms

open scoped Classical in
/-- The canonical Betti comparison sends every degree-four cycle class of a smooth projective
complex fourfold to the middle Hodge component. -/
private theorem fourfoldCycleClass_mem_hodgePiece
    (V : SmoothProjectiveComplexVariety) [SmoothOfRelativeDimension 4 V.over.hom]
    (a : TensorProduct ℤ ℚ (ChowGroup V.scheme 2)) :
    let X := V.over
    letI : IsLocallyNoetherian X.left := inferInstanceAs (IsLocallyNoetherian V.scheme)
    letI : LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType V.structureMap)
    letI : ∀ U : TopologicalSpace.Opens (ComplexPoint X), ParacompactSpace U :=
      openParacompactSpace X
    let T := TopCat.of (ComplexPoint X)
    let c := projectiveCohomologicalClass X 4 2 a
    fieldToDeRhamCohomologyLinear ℚ X 4
        ((rationalCohomologyLinearEquivSingularCohomology X 4).symm
          ((cochainModelComparison ℚ T 4).inv c)) ∈ hodgePiece X 2 2 4 := by
  intro X T c
  have hType (u) (hu : u ∈ hodgeClasses ℚ X 2) :
      fieldToDeRhamCohomologyLinear ℚ X 4 u ∈ hodgePiece X 2 2 4 :=
    Submodule.mem_comap.mp hu
  apply hType
  have hCycle := (cycleClass_mem_hodgeClasses V 4 2).1
    (by decide : 0 ≤ (2 : ℤ) ∧ (2 : ℤ) ≤ 4)
  dsimp only at hCycle
  simp only [Nat.cast_ofNat, Int.reduceSub, Int.reduceToNat, Nat.reduceMul,
    eq_mp_eq_cast, cast_eq] at hCycle
  have hComparison := chosenWitnessTransportDirect T 4 c
  change _ = (cochainModelComparison ℚ T 4).inv c at hComparison
  simp only [Iso.toLinearEquiv_apply] at hComparison
  rw [← hComparison]
  dsimp only [c, T, X]
  with_reducible_and_instances exact hCycle a

open scoped Classical in
/-- The Betti class of a nonambient integral surface on a smooth cubic fiber is of type
`(2,2)` and lies outside the rational hyperplane-square line. -/
@[blueprint "nonambient_cubic_surface_hodge_class"]
theorem nonambientCubicSurfaceHodgeClass
    (b : ComplexPoint (Over.mk
      («def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom)))
    (D : pointsOfDimension (cubicFiberX b).left 2)
    (hD : ¬ cubicSurfaceClassAmbient b D) :
    let X := cubicFiberX b
    let geometry := cubicFiberGeometry b
    letI : X.left.Over (Spec (CommRingCat.of ℂ)) := ⟨X.hom⟩
    letI : IsClosedImmersion (cubicFiberEmbedding b).left :=
      (cubicFiberEmbedding_left b).symm ▸ geometry.2.1
    letI : AlgebraicGeometry.IsIntegral X.left := geometry.2.2.1
    letI : IsLocallyNoetherian X.left := geometry.2.2.2.1
    letI : IsProjective X.hom := geometry.2.2.2.2.1
    letI : LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ)) := geometry.2.2.2.2.2.1
    letI : Smooth X.hom := geometry.2.2.2.2.2.2.1
    letI : SmoothOfRelativeDimension 4 X.hom := geometry.2.2.2.2.2.2.2
    letI : ∀ U : TopologicalSpace.Opens (ComplexPoint X), ParacompactSpace U :=
      openParacompactSpace X
    let T := TopCat.of (ComplexPoint X)
    let a := (1 : ℚ) ⊗ₜ[ℤ] cycleClass
        (⟨Function.locallyFinsuppWithin.single D.1 1,
          Chow.single_mem_cyclesOfDimension D.2⟩ : cyclesOfDimension X.left 2)
    let c := projectiveCohomologicalClass X 4 2 a
    let cSheaf := (rationalCohomologyLinearEquivSingularCohomology X 4).symm
      ((cochainModelComparison ℚ T 4).inv c)
    let h := hyperplaneClass X (cubicFiberEmbedding b)
    fieldToDeRhamCohomologyLinear ℚ X 4 cSheaf ∈ hodgePiece X 2 2 4 ∧
      c ∉ Submodule.span ℚ {(singularCohomologyCupPower T h).1 2} := by
  intro X geometry T a c cSheaf h
  constructor
  · let V : SmoothProjectiveComplexVariety :=
      { scheme := X.left
        structureMap := X.hom
        isIntegral := geometry.2.2.1
        smooth := geometry.2.2.2.2.2.2.1
        projective := geometry.2.2.2.2.1 }
    have hOver : V.over = X := by
      refine CostructuredArrow.obj_ext V.over X (Over.mk_left X.hom) ?_
      exact (Category.id_comp X.hom).trans (Over.mk_hom X.hom).symm
    let CycleHodge (Y : Over (Spec (CommRingCat.of ℂ))) : Prop :=
      ∀ [AlgebraicGeometry.IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
        [IsLocallyNoetherian Y.left] [LocallyOfFiniteType (Y.left ↘ Spec (CommRingCat.of ℂ))]
        [SmoothOfRelativeDimension 4 Y.hom]
        [∀ U : TopologicalSpace.Opens (ComplexPoint Y), ParacompactSpace U]
        (z : TensorProduct ℤ ℚ (ChowGroup Y.left 2)),
        let S := TopCat.of (ComplexPoint Y)
        let d := projectiveCohomologicalClass Y 4 2 z
        fieldToDeRhamCohomologyLinear ℚ Y 4
            ((rationalCohomologyLinearEquivSingularCohomology Y 4).symm
              ((cochainModelComparison ℚ S 4).inv d)) ∈ hodgePiece Y 2 2 4
    have hBundled : CycleHodge V.over := by
      intro _ _ _ _ _ hDim _ z
      have hHodge := @fourfoldCycleClass_mem_hodgePiece V hDim z
      dsimp only at hHodge ⊢
      with_reducible_and_instances exact hHodge
    have hFiber : CycleHodge X :=
      @Eq.mp (CycleHodge V.over) (CycleHodge X) (congrArg CycleHodge hOver) (@hBundled)
    have hHodge := @hFiber geometry.2.2.1 geometry.2.2.2.2.2.2.1 geometry.2.2.2.2.1
      geometry.2.2.2.1 geometry.2.2.2.2.2.1 geometry.2.2.2.2.2.2.2
      (@openParacompactSpace X geometry.2.2.2.2.1 geometry.2.2.1 geometry.2.2.2.2.2.2.1) a
    dsimp only at hHodge
    dsimp only [cSheaf, c, T]
    with_reducible_and_instances exact hHodge
  · intro hc
    apply hD
    intro _ _ _ _ _ _ ι _ hι
    have hEmbedding : ι = cubicFiberEmbedding b :=
      Over.OverMorphism.ext (hι.trans (cubicFiberEmbedding_left b).symm)
    subst ι
    intro T' h'
    rw [Submodule.span_singleton_le_iff_mem]
    dsimp only [T', h']
    dsimp only [c, a, h, T] at hc
    with_reducible_and_instances exact hc

end HodgeAtoms
