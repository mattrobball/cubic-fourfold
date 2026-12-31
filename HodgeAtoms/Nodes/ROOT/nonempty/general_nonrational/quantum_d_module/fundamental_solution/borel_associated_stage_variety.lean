module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
public import HodgeAtoms.Nodes.Concepts.borel_associated_bundle_chart
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient_public.torsorObject
import HodgeAtoms.Nodes.Concepts.borel_stage_unfold.api
import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api
import HodgeAtoms.Nodes.«def».chow.good_pair_quotient_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_at_zero.degree_zero_primary_correlators.fiber_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.child1.projective_base_change
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.families_cover.geometrically_integral_fiber_locus_dvr
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Other.AlgebraicGeometry.Cycle.SmoothPair.PointCoclassSection
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Correspondences.Action

public noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Stack HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms
universe u
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Smoothness of given relative dimension descends to an associated bundle. -/
theorem associatedBundle_smooth_dimension {K : Scheme.{u}} {G U X B : Over K}
    [GrpObj G] [ModObj G U] {actX : G ⊗ X ⟶ X} {π : U ⟶ B}
    [IsFppfGTorsor (G := G) π] {Y : Over B.left}
    {cover : U ⊗ X ⟶ (Over.map B.hom).obj Y}
    (h : IsAlgebraicAssociatedBundle γ[G,U] actX π Y cover)
    (d : ℕ) [SmoothOfRelativeDimension d X.hom] : SmoothOfRelativeDimension d Y.hom := by
  have hpb : IsPullback cover.left (fst U X).left Y.hom π.left :=
    ((isAlgebraicAssociatedBundle_iff _ _ _ _ _).mp h).1.map (Over.forget K)
  have : IsZariskiLocalAtTarget (@SmoothOfRelativeDimension d) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (P := @SmoothOfRelativeDimension d)
      (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d))
  have : MorphismProperty.DescendsAlong (@SmoothOfRelativeDimension d)
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :=
    MorphismProperty.descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation _
  exact MorphismProperty.of_isPullback_of_descendsAlong (P := @SmoothOfRelativeDimension d)
    (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) hpb.flip
    ⟨⟨IsFppfGTorsor.isSurjective (G := G), IsFppfGTorsor.isFlat (G := G)⟩,
      IsFppfGTorsor.locallyOfFinitePresentation (G := G)⟩
    (inferInstanceAs (SmoothOfRelativeDimension d (pullback.fst U.hom X.hom)))

/-- The one-fold evaluation product recovers integrality and projectivity of the target. -/
theorem borelStage_singleton_product (B : Over S) (Y : Over B.left)
    (hi : IsIntegral ((Over.map B.hom).obj (∏ᶜ fun _ : Fin 1 => Y)).left)
    (hp : IsProjective ((Over.map B.hom).obj (∏ᶜ fun _ : Fin 1 => Y)).hom) :
    IsIntegral ((Over.map B.hom).obj Y).left ∧ IsProjective ((Over.map B.hom).obj Y).hom := by
  let e := (Over.map B.hom).mapIso (productUniqueIso (fun _ : Fin 1 => Y))
  let i := (Over.forget S).mapIso e
  refine ⟨@isIntegral_of_iso _ _ i hi, ?_⟩
  have h := isProjective_comp_iso i.symm hp
  exact (congrArg IsProjective e.inv.w).mp h

/-- Extract a smooth projective total space with the marked algebraic and analytic charts
from a one-marked geometric Borel stage. -/
theorem geometricStage_associated_variety
    (W : SmoothProjectiveComplexVariety) [ModObj (T).X W.over]
    [MulAction ℂˣ (ComplexPoint W.over)] (s : ℕ)
    (stage : FiniteBorelDescendantStage PUnit.{1} 1 s (2*s)
      (borelApproximation (ComplexPoint W.over) s) (borelApproximation PUnit.{1} s))
    (h : IsGeometricStableMapBorelStage W 1 0 s stage) :
    ∃ (v d : ℤ) (a : EdidinGrahamStablePair (K := ℂ) 1 v d),
      let ρ : T ⟶ T := 𝟙 T
      let B := a.pair.quotient
      let U := a.pair.torsorObject.E
      letI := a.pair.action
      ∃ (Y : Over B.left) (eB : ComplexPoint B ≃ₜ borelApproximation PUnit.{1} s)
        (eY : ComplexPoint ((Over.map B.hom).obj Y) ≃ₜ borelApproximation (ComplexPoint W.over) s)
        (coordinates : ComplexPoint U ≃ₜ (Units.nonZeroSubMul ℂ (Fin (s+1) → ℂ)))
        (labels : ULift.{0} (Fin a.pair.dimension) ≃ ULift.{0} (Fin 1) × ULift.{0} (Fin (s+1)))
        (cover : U ⊗ W.over ⟶ (Over.map B.hom).obj Y),
        (∀ u : ComplexPoint U, ∀ j : Fin (s+1),
          (coordinates u).val j = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
            ((u ≫ a.pair.openTorsor.eps).left.appTop (AffineSpace.coord S (labels.symm (⟨0⟩, ⟨j⟩))))) ∧
        BorelAssociatedBundleChart s U W.over B Y a.pair.torsorObject.π cover coordinates eB eY ∧
        IsAlgebraicAssociatedBundle (ModObj.smul (M := (T).X) (X := U))
          ((ρ.hom.hom ▷ W.over) ≫ ModObj.smul (M := (T).X) (X := W.over))
          a.pair.torsorObject.π Y cover ∧
        IsIntegral ((Over.map B.hom).obj Y).left ∧ IsProjective ((Over.map B.hom).obj Y).hom ∧
        SmoothOfRelativeDimension (TopologicalSpace.dim W.over.left) Y.hom ∧
        SmoothOfRelativeDimension (TopologicalSpace.dim W.over.left + s)
          ((Over.map B.hom).obj Y).hom := by
  let ht : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
  let m := (stableMapEquivariantChowStack W T ht 1 0 (𝟙 T)).toStackOver.chowDimension
  let a := mkStandardStablePair (k := ℂ) (r := 1) (m+1) m (s+1) (by omega)
  let := a.pair.action
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hd, _, _, _, hs⟩ :=
    IsGeometricStableMapBorelStage.unfold W 1 0 s stage h
  obtain ⟨_, Y, eB, eY, coords, labels, cover, _, _, hcoords, hchart, hassoc, _, hi, _, hp, _⟩ :=
    IsStableMapAssociatedBorelStage.unfold W T ht (𝟙 T) 1 0 a s stage _ _ _ _ _ _ _ _ hs
  have hvar := borelStage_singleton_product a.pair.quotient Y hi hp
  have := SmoothOfRelativeDimension.of_isIntegral W.over.hom
  have hy := associatedBundle_smooth_dimension hassoc (TopologicalSpace.dim W.over.left)
  refine ⟨m+1, m, a, Y, eB, eY, coords, labels, cover, hcoords, hchart, hassoc,
    hvar.1, hvar.2, hy, ?_⟩
  have hb := pair_quotient_smoothOfRelativeDimension 1 (k := ℂ) a
  change a.pair.dimension = s+1 at hd
  rw [hd, Nat.add_sub_cancel] at hb
  exact smoothOfRelativeDimension_comp (TopologicalSpace.dim W.over.left) s Y.hom a.pair.quotient.hom

/-- The input covector with one marking in degree zero supplies a geometric stage
for every approximation index, even though its numerical value vanishes. -/
theorem geometricInputs_one_mark_stage (W : SmoothProjectiveComplexVariety)
    [ModObj (T).X W.over] [MulAction ℂˣ (ComplexPoint W.over)]
    [ContinuousSMul ℂˣ (ComplexPoint W.over)] (s : ℕ) :
    let H := BorelCohomologyRing (ComplexPoint W.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
    ∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (cor : effectiveNumericalCurveClasses W.structureMap → ℕ → List H →
        Module.Dual (Polynomial ℂ) H), GeometricBorelFundamentalSolutionInputs W B cor →
    ∃ stage : FiniteBorelDescendantStage PUnit.{1} 1 s (2*s)
        (borelApproximation (ComplexPoint W.over) s) (borelApproximation PUnit.{1} s),
      IsGeometricStableMapBorelStage W 1 0 s stage := by
  classical
  intro H B cor h
  obtain ⟨stages,mark,_,_⟩ := (h.2 0 0 [] 1).1
  have hm : 0 ∈ representedStableMapHomologyClasses W.over 0 := by
    apply (Set.Finite.mem_toFinset (representedStableMapHomologyClasses_finite W 0)).mp
    rw [fiber_zero]
    exact Finset.mem_singleton_self _
  let c : representedStableMapNumericalFiber W 0 :=
    ⟨(0,0), (mem_representedStableMapNumericalFiber W 0 (0,0)).mpr ⟨hm,rfl⟩⟩
  exact ⟨_, mark s c⟩

/-- Fixing a point of the torsor identifies X with the closed fibre over its image. -/
theorem associatedBundle_fibre_closed {G U X B : Over S}
    {actU : G ⊗ U ⟶ U} {actX : G ⊗ X ⟶ X} {π : U ⟶ B} {Y : Over B.left}
    {cover : U ⊗ X ⟶ (Over.map B.hom).obj Y}
    (h : IsAlgebraicAssociatedBundle actU actX π Y cover) (u : ComplexPoint U) :
    let p : X ⟶ U := Over.homMk (X.hom ≫ u.left) (by
      rw [Category.assoc, u.w]; exact Category.comp_id _)
    let j := lift p (𝟙 X) ≫ cover
    IsPullback j.left X.hom Y.hom (u ≫ π).left ∧ IsClosedImmersion j.left := by
  intro p j
  have hpb : IsPullback cover.left (fst U X).left Y.hom π.left :=
    ((isAlgebraicAssociatedBundle_iff _ _ _ _ _).mp h).1.map (Over.forget S)
  have hleft : IsPullback (lift p (𝟙 X)).left X.hom (fst U X).left u.left := by
    have hright : IsPullback (snd U X).left (fst U X).left X.hom U.hom :=
      (IsPullback.of_hasPullback U.hom X.hom).flip
    have hf : (lift p (𝟙 X)).left ≫ (fst U X).left = X.hom ≫ u.left :=
      congrArg (fun k : X ⟶ U => k.left) (lift_fst p (𝟙 X))
    refine IsPullback.of_right ?_ hf hright
    have hs : (lift p (𝟙 X)).left ≫ (snd U X).left = 𝟙 X.left :=
      congrArg (fun k : X ⟶ X => k.left) (lift_snd p (𝟙 X))
    rw [hs, u.w]
    exact IsPullback.of_id_fst
  have hj : IsPullback j.left X.hom Y.hom (u ≫ π).left := hleft.paste_horiz hpb
  exact ⟨hj, MorphismProperty.of_isPullback (P := @AlgebraicGeometry.IsClosedImmersion) hj.flip
    (ComplexPoint.complexPoint_isClosedImmersion B (u ≫ π))⟩

end HodgeAtoms
